package lymc.elab

import java.util.IdentityHashMap
import lymc.core.LName
import lymc.frontend.SourceShape
import lymc.frontend.SourceSpan
import lymc.frontend.ast.*
import lymc.frontend.functionShape
import lymc.frontend.groupWidths
import lymc.frontend.substitute
import lymc.frontend.typeShape

/**
 * Keep source grouping during elaboration. Two different groups can have identical
 * kernel types. A type substitution therefore has a source component as well.
 * Expression keys are identities within a declaration, never source spellings.
 */
internal class FunctionGrouping(
    private val names: Map<String, List<List<LogicNameBinding>>>,
    private val reads: DeclarationReads? = null,
    private val inferredValue: (LName) -> SourceShape? = { null },
) {
    private val expected = IdentityHashMap<Expr, SourceShape>()
    private val inferred = IdentityHashMap<Expr, SourceShape>()

    private fun binding(name: String): LogicNameBinding? {
        val candidates = names[name]?.firstOrNull().orEmpty()
        // A group mismatch can reject a proof alternative before the ordinary
        // term lookup runs. Preserve that input even though no term survives.
        reads?.lookup(BindingQuery.Direct(name), candidates.map { it.name }.distinct())
        return candidates.singleOrNull()
    }
    private fun alias(name: String) = binding(name)?.aliasShape

    fun type(source: TypeAst?): SourceShape? = source?.let { typeShape(it, ::alias) }

    fun definition(decl: FunDecl) {
        val body = decl.body ?: return
        val result = decl.functionShape { name ->
            if (decl.typeParams.any { it.name == name }) null else alias(name)
        }.result
        expect(body, result)
    }

    /** Push the declared result type into each expression that can produce that value. */
    fun expect(value: Expr, shape: SourceShape?) {
        if (shape == null || shape is SourceShape.Parameter) return
        when (value) {
            is Expr.Block -> (value.result ?: (value.statements.lastOrNull() as? ReturnStmt)?.value)?.let { expect(it, shape) }
            is Expr.If -> {
                expect(value.thenBranch, shape)
                expect(value.elseBranch, shape)
            }
            is Expr.When -> value.cases.forEach { expect(it.body, shape) }
            is Expr.WithContext -> expect(value.body, shape)
            is Expr.Try -> {
                expect(value.body, shape)
                value.handlers.forEach { expect(it.body, shape) }
            }
            is Expr.Lambda -> {
                expected[value] = shape
                if (shape is SourceShape.Function && value.params.size == shape.parameters.size) expect(value.body, shape.result)
            }
            else -> expected[value] = shape
        }
    }

    fun lambdaInput(lambda: Expr.Lambda, index: Int): SourceShape? =
        (expected[lambda] as? SourceShape.Function)?.parameters?.getOrNull(index)

    fun expectedFunction(expression: Expr): SourceShape.Function? = expected[expression] as? SourceShape.Function

    fun check(value: Expr, scope: LogicScope) {
        if (value !is Expr.Call && value !in expected) return
        val actual = shape(value, scope)
        unify(expected[value], actual, value.span)
    }

    private fun reference(name: String, scope: LogicScope, callee: Boolean = false): SourceShape? {
        val local = scope.localGroups(name)
        if (local != null) return local.shape
        if (scope.hasLocalName(name.substringBefore('.'))) return null
        val binding = binding(name) ?: return null
        val function = binding.functionShape ?: return binding.valueShape ?: inferredValue(binding.name)
        // A bare nullary logical constant already denotes its result. Its empty
        // declaration group is not an arrow in the type of the resulting value.
        return if (!callee && !function.isProgram && function.parameters.isEmpty()) function.result else function
    }

    fun shape(value: Expr, scope: LogicScope): SourceShape? {
        inferred[value]?.let { return it }
        val result = when (value) {
            is Expr.Name -> reference(value.value, scope)
            is Expr.Field -> logicName(value)?.let { reference(it, scope) }
            is Expr.TypeApply -> shape(value.callee, scope).substitute(value.args.map(::type))
            is Expr.Call -> application(value, scope)
            is Expr.Lambda -> {
                val target = expected[value] as? SourceShape.Function
                val inputs = value.params.mapIndexed { i, param -> type(param.type) ?: target?.parameters?.getOrNull(i) }
                val result = target?.takeIf { it.parameters.size == inputs.size }?.result ?: inferred[value.body] ?: run {
                    var local = scope
                    for ((i, parameter) in value.params.withIndex()) {
                        local = local.withGroupBinding(parameter.name, inputs[i].applicationGroups())
                    }
                    shape(value.body, local)
                }
                SourceShape.Function(inputs, result)
            }
            is Expr.Block -> block(value, scope)
            is Expr.If -> common(listOf(value.thenBranch, value.elseBranch), scope)
            is Expr.When -> common(value.cases.map { it.body }, scope) { value.cases[it].pattern }
            is Expr.Try -> common(listOf(value.body) + value.handlers.map { it.body }, scope) {
                value.handlers.getOrNull(it - 1)?.pattern
            }
            is Expr.WithContext -> {
                var local = scope
                for (entry in value.entries) {
                    val name = entry.name ?: continue
                    local = local.withGroupBinding(name, shape(entry.value, local).applicationGroups())
                }
                shape(value.body, local)
            }
            is Expr.PairLiteral -> SourceShape.Applied(listOf(shape(value.first, scope), shape(value.second, scope)))
            is Expr.ListLiteral -> common(value.elements, scope)?.let { SourceShape.Applied(listOf(it)) }
            else -> null
        }
        if (result != null) inferred[value] = result
        return result
    }

    private fun block(block: Expr.Block, scope: LogicScope): SourceShape? {
        val result = block.result ?: (block.statements.lastOrNull() as? ReturnStmt)?.value ?: return null
        inferred[result]?.let { return it }
        var local = scope
        fun bind(name: String, shape: SourceShape?) {
            local = local.withGroupBinding(name, shape.applicationGroups())
        }
        for (statement in block.statements) when (statement) {
            is ValStmt -> bind(statement.name, type(statement.type) ?: shape(statement.value, local))
            is VarStmt -> bind(statement.name, type(statement.type) ?: shape(statement.value, local))
            is DestructureValStmt -> statement.bindings.forEach { bind(it, null) }
            is LocalFunStmt -> statement.declarations.forEach { bind(it.name, it.functionShape(::alias)) }
            else -> Unit
        }
        return shape(result, local)
    }

    private inline fun common(
        branches: List<Expr>, scope: LogicScope, pattern: (Int) -> Pattern? = { null },
    ): SourceShape? {
        var result: SourceShape? = null
        for ((index, branch) in branches.withIndex()) {
            var local = scope
            for (name in pattern(index)?.boundNames().orEmpty()) local = local.withGroupBinding(name, null)
            val actual = shape(branch, local) ?: continue
            unify(result, actual, branch.span)
            result = actual
        }
        return result
    }

    private fun application(call: Expr.Call, scope: LogicScope): SourceShape? {
        val applied = call.callee as? Expr.TypeApply
        val base = applied?.callee ?: call.callee
        val name = logicName(base)
        val head = if (name == null) shape(base, scope) else reference(name, scope, callee = true)
        val function = head as? SourceShape.Function ?: return null
        // Explicit and inferred arguments share the same substitution. A result used as
        // the next callee has already undergone the substitution of its previous group.
        val inputs = Inputs(function, applied?.args.orEmpty())
        val labels = if (call.argumentNames.isEmpty()) null else
            name?.let(::binding)?.parameterNames?.takeLast(function.parameters.size)
        if (function.parameters.size == call.args.size) {
            for ((i, actual) in call.args.withIndex()) {
                val slot = call.argumentNames.getOrNull(i)?.let { labels?.indexOf(it) } ?: i
                inputs.written(slot, actual, scope)
            }
        }
        return inputs.result()
    }

    /** One substitution for the whole call, including lexical arguments selected during checking. */
    inner class Inputs(private val function: SourceShape.Function, types: List<TypeAst?>) {
        private val arguments = types.mapTo(mutableListOf(), ::type)

        fun written(slot: Int, actual: Expr, scope: LogicScope) {
            val formal = function.parameters.getOrNull(slot) ?: return
            expect(actual, formal.substitute(arguments))
            unify(formal, shape(actual, scope), actual.span, arguments)
        }

        fun context(slot: Int, shape: SourceShape?, span: SourceSpan) {
            val formal = function.parameters.getOrNull(slot) ?: return
            unify(formal, shape, span, arguments)
        }

        fun result() = function.result.substitute(arguments)
    }

    private fun unify(
        formal: SourceShape?, actual: SourceShape?, span: SourceSpan, arguments: MutableList<SourceShape?>? = null,
    ) {
        if (formal == null || actual == null) return
        when {
            formal is SourceShape.Parameter && arguments != null -> {
                while (arguments.size <= formal.index) arguments.add(null)
                val previous = arguments[formal.index]
                if (previous == null) arguments[formal.index] = actual
                else unify(previous, actual, span)
            }
            formal is SourceShape.Function && actual is SourceShape.Function -> {
                if (formal.parameters.size != actual.parameters.size) {
                    throw LogicDiagnostic(span, "parameter group mismatch: expected ${formal.groupWidths()}, got ${actual.groupWidths()}")
                }
                for (i in formal.parameters.indices) unify(formal.parameters[i], actual.parameters[i], span, arguments)
                unify(formal.result, actual.result, span, arguments)
            }
            formal is SourceShape.Applied && actual is SourceShape.Applied ->
                formal.arguments.forEachIndexed { index, part -> unify(part, actual.arguments.getOrNull(index), span, arguments) }
        }
    }
}

internal fun SourceShape?.applicationGroups(): ApplicationGroups? =
    this?.let { ApplicationGroups(it.groupWidths(), shape = it) }
