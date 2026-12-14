package lymc.elab

import lymc.core.CoreTypeQueries
import lymc.core.LName
import lymc.core.LymTerm
import lymc.core.weaken
import lymc.frontend.SourceSpan
import lymc.frontend.ast.AssignStmt
import lymc.frontend.ast.DestructureValStmt
import lymc.frontend.ast.Expr
import lymc.frontend.ast.ExprStmt
import lymc.frontend.ast.FieldAssignStmt
import lymc.frontend.ast.ForStmt
import lymc.frontend.ast.GhostStmt
import lymc.frontend.ast.Param
import lymc.frontend.ast.Pattern
import lymc.frontend.ast.ProofBlock
import lymc.frontend.ast.ProofStmt
import lymc.frontend.ast.ReturnStmt
import lymc.frontend.ast.Stmt
import lymc.frontend.ast.TypeAst
import lymc.frontend.ast.ValStmt
import lymc.frontend.ast.VarStmt
import lymc.frontend.ast.WhileStmt
import lymc.sir.SirHeapPhase

/** Value syntax in a heap observation, including values authored inside an explicit type argument. */
internal sealed interface HeapObservationSyntax {
    val source: Any

    data class Expression(override val source: Expr) : HeapObservationSyntax
    data class TypeArgument(override val source: TypeAst) : HeapObservationSyntax

    fun elaborate(terms: LogicTerms, scope: LogicScope, expected: LymTerm?): LymTerm = when (this) {
        is Expression -> terms.expr(source, scope, expected)
        is TypeArgument -> terms.typeTerm(source, scope, expected)
    }

    fun name(): Expr.Name? = when (this) {
        is Expression -> source as? Expr.Name
        is TypeArgument -> (source as? TypeAst.Name)?.let { name ->
            name.parts.singleOrNull()?.let { Expr.Name(it, name.span, name.resolution) }
        }
    }

    fun bindingName(): String? = when (this) {
        is Expression -> (source as? Expr.Name)?.value
        is TypeArgument -> (source as? TypeAst.Name)?.parts?.first()
    }

    data class Member(val receiver: HeapObservationSyntax, val name: String, val span: SourceSpan)

    fun member(): Member? = when (this) {
        is Expression -> (source as? Expr.Field)?.let { Member(Expression(it.target), it.name, it.span) }
        is TypeArgument -> when (val type = source) {
            is TypeAst.Field -> Member(TypeArgument(type.target), type.name, type.span)
            is TypeAst.Name -> if (type.parts.size < 2 || type.resolution != null) null else {
                val receiver = TypeAst.Name(type.parts.dropLast(1), type.span)
                Member(TypeArgument(receiver), type.parts.last(), type.span)
            }
            else -> null
        }
    }

    data class Call(val target: HeapObservationSyntax, val argument: HeapObservationSyntax?)

    fun call(): Call? = when (this) {
        is Expression -> (source as? Expr.Call)?.takeIf {
            it.args.size <= 1 && it.using.isEmpty() && it.gives == null && it.argumentNames.none { name -> name != null }
        }?.let { Call(Expression(it.callee), it.args.singleOrNull()?.let(::Expression)) }
        is TypeArgument -> (source as? TypeAst.App)?.takeIf {
            it.args.size <= 1 && it.isValueApplication && it.universeArgs == null && it.argumentNames.none { name -> name != null }
        }?.let { Call(TypeArgument(it.callee), it.args.singleOrNull()?.let(::TypeArgument)) }
    }

    fun oldArgument(terms: LogicTerms, scope: LogicScope, recordLookup: Boolean = false): HeapObservationSyntax? {
        val call = call() ?: return null
        val name = call.target.name() ?: return null
        val argument = call.argument ?: return null
        return argument.takeIf { terms.isImplicitOld(name, scope, recordLookup) }
    }
}

/** A logical selector is a closed definition applied to the indices of
 * the actual receiver and the receiver itself. Resolve the authored call
 * normally, substituting only the already bound heap read at its argument. */
internal fun HeapObservationSyntax.logicalSelection(
    terms: LogicTerms, kernel: CoreTypeQueries, scope: LogicScope, time: SirHeapPhase,
    argument: HeapObservationSyntax, value: LymTerm,
): Pair<LName, LymTerm>? {
    val (family, indices) = familyApplication(kernel.whnf(scope.context, kernel.infer(scope.context, value)))
    if (family == null) return null
    val observing = LogicalHeapObservationScope(time) { expression, at, _, _ ->
        if (expression.source === argument.source) value.weaken(at.bindings.size - scope.bindings.size) else null
    }
    val selected = elaborate(terms, scope.copy(heapObservation = observing), null)
    val (definition, arguments) = familyApplication(selected)
    if (definition == null || definition.levels != family.levels || arguments != indices + value ||
        kernel.environment.lookup(definition.name)?.kind?.definition != true) return null
    return definition.name to selected
}

/** Find candidates before reserving observation binders. The resolver still checks their actual lexical scope. */
internal fun Expr.visitHeapObservationSyntax(
    shadowed: Set<String> = emptySet(), visit: (HeapObservationSyntax, Set<String>) -> Unit,
) {
    fun scan(expression: Expr) = expression.visitHeapObservationSyntax(shadowed, visit)
    fun type(annotation: TypeAst) = annotation.visitHeapObservationSyntax(shadowed, visit)
    fun statement(item: Stmt, locals: Set<String>): Set<String> {
        fun value(expression: Expr) = expression.visitHeapObservationSyntax(locals, visit)
        fun annotation(ast: TypeAst) = ast.visitHeapObservationSyntax(locals, visit)
        return when (item) {
            is ValStmt -> { item.type?.let(::annotation); value(item.value); locals + item.name }
            is VarStmt -> { item.type?.let(::annotation); value(item.value); locals + item.name }
            is DestructureValStmt -> { value(item.value); locals + item.bindings }
            is AssignStmt -> { value(item.value); locals }
            is FieldAssignStmt -> { value(item.target); value(item.value); locals }
            is ExprStmt -> { value(item.expr); locals }
            is ReturnStmt -> { item.value?.let(::value); locals }
            is WhileStmt -> {
                value(item.condition)
                item.contracts.forEach { value(it.expr) }
                item.decreases?.let { value(it.expr) }
                value(item.body)
                locals
            }
            is ForStmt -> {
                value(item.traversal)
                val head = locals + item.progress?.names.orEmpty()
                item.contracts.forEach { it.expr.visitHeapObservationSyntax(head, visit) }
                item.body.visitHeapObservationSyntax(head + item.pattern.heapBindingNames() + item.yielded?.names.orEmpty(), visit)
                locals + listOfNotNull(item.completion)
            }
            is GhostStmt -> statement(item.statement, locals)
            else -> locals
        }
    }
    visit(HeapObservationSyntax.Expression(this), shadowed)
    when (this) {
        is Expr.Check -> { scan(proposition); proof?.visitHeapObservationSyntax(shadowed, visit) }
        is Expr.ListLiteral -> elements.forEach(::scan)
        is Expr.PairLiteral -> { scan(first); scan(second) }
        is Expr.Index -> { scan(target); scan(index) }
        is Expr.Range -> { scan(start); scan(end) }
        is Expr.Unary -> scan(expr)
        is Expr.TypeOperand -> type.visitHeapObservationSyntax(shadowed, visit)
        is Expr.Binary -> { scan(left); scan(right) }
        is Expr.Call -> { scan(callee); args.forEach(::scan); using.forEach { scan(it.proof) } }
        is Expr.TypeApply -> { scan(callee); args.forEach(::type) }
        is Expr.Field -> scan(target)
        is Expr.InterfaceCast -> { scan(value); type(target) }
        is Expr.SafeCast -> { scan(value); type(target) }
        is Expr.Lambda -> body.visitHeapObservationSyntax(params.visitHeapDomains(shadowed, visit), visit)
        is Expr.Pi -> { type(param.type); body.visitHeapObservationSyntax(shadowed + param.name, visit) }
        is Expr.If -> { scan(condition); scan(thenBranch); scan(elseBranch) }
        is Expr.Throw -> scan(value)
        is Expr.Try -> {
            scan(body)
            for (handler in handlers) {
                val locals = shadowed + handler.pattern.heapBindingNames()
                handler.guard?.visitHeapObservationSyntax(locals, visit)
                handler.body.visitHeapObservationSyntax(locals, visit)
            }
            finalizer?.let(::scan)
        }
        is Expr.When -> {
            scan(subject)
            motive?.let { it.result.visitHeapObservationSyntax(shadowed + it.binders, visit) }
            for (case in cases) {
                val locals = shadowed + case.pattern.heapBindingNames()
                case.guard?.visitHeapObservationSyntax(locals, visit)
                case.body.visitHeapObservationSyntax(locals, visit)
            }
        }
        is Expr.Block -> {
            val locals = statements.fold(shadowed) { current, item -> statement(item, current) }
            result?.visitHeapObservationSyntax(locals, visit)
        }
        is Expr.WithContext -> {
            var locals = shadowed
            for (entry in entries) {
                entry.value.visitHeapObservationSyntax(locals, visit)
                entry.name?.let { locals = locals + it }
            }
            body.visitHeapObservationSyntax(locals, visit)
        }
        else -> Unit
    }
}

private fun ProofBlock.visitHeapObservationSyntax(shadowed: Set<String>, visit: (HeapObservationSyntax, Set<String>) -> Unit) {
    for (statement in statements) {
        val branches = when (statement) {
            is ProofStmt.Action -> {
                statement.call.visitHeapObservationSyntax(shadowed, visit)
                statement.caseBlock.orEmpty()
            }
            is ProofStmt.When -> {
                statement.subject.visitHeapObservationSyntax(shadowed, visit)
                statement.branches
            }
            is ProofStmt.Unsupported -> emptyList()
        }
        for (branch in branches) {
            val locals = shadowed + branch.pattern.heapBindingNames() + branch.inductionHypotheses
            branch.proof.visitHeapObservationSyntax(locals, visit)
        }
    }
}

internal fun TypeAst.visitHeapObservationSyntax(shadowed: Set<String>, visit: (HeapObservationSyntax, Set<String>) -> Unit) {
    fun scan(annotation: TypeAst) = annotation.visitHeapObservationSyntax(shadowed, visit)
    visit(HeapObservationSyntax.TypeArgument(this), shadowed)
    when (this) {
        is TypeAst.App -> { scan(callee); args.forEach(::scan) }
        is TypeAst.Field -> scan(target)
        is TypeAst.Pi -> { scan(domain); codomain.visitHeapObservationSyntax(paramName?.let { shadowed + it } ?: shadowed, visit) }
        is TypeAst.Operator -> { left?.let(::scan); scan(right) }
        is TypeAst.Equality -> { scan(left); scan(right) }
        is TypeAst.Lambda -> body.visitHeapObservationSyntax(params.visitHeapDomains(shadowed, visit), visit)
        is TypeAst.Callable -> {
            var locals = params.visitHeapDomains(shadowed, visit)
            result.visitHeapObservationSyntax(locals, visit)
            for (clause in requirements) {
                clause.expr.visitHeapObservationSyntax(locals, visit)
                clause.error?.visitHeapObservationSyntax(locals, visit)
                clause.proofName?.let { locals = locals + it }
            }
            ensures.forEach { it.expr.visitHeapObservationSyntax(locals + "result", visit) }
            exceptional?.expr?.visitHeapObservationSyntax(locals + "error", visit)
            effects?.visitHeapObservationSyntax(locals, visit)
            reads?.places?.forEach { it.visitHeapObservationSyntax(locals, visit) }
            modifies?.places?.forEach { it.visitHeapObservationSyntax(locals, visit) }
        }
        else -> Unit
    }
}

private fun List<Param>.visitHeapDomains(shadowed: Set<String>, visit: (HeapObservationSyntax, Set<String>) -> Unit): Set<String> =
    fold(shadowed) { locals, parameter ->
        parameter.type.visitHeapObservationSyntax(locals, visit)
        locals + parameter.name
    }

internal fun Pattern.heapBindingNames(): List<String> = when (this) {
    is Pattern.Binding -> listOf(name)
    is Pattern.Alias -> listOf(name) + pattern.heapBindingNames()
    is Pattern.Constructor -> args.flatMap { it.heapBindingNames() }
    is Pattern.Wildcard -> emptyList()
}
