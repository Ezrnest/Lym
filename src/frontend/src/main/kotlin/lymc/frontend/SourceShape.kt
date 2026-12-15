package lymc.frontend

import lymc.frontend.ast.*

/**
 * Part of a source type lost when a group of arguments becomes successive Pi binders.
 * A null subtree has no known grouping. Type parameters use declaration order, independent
 * of their spelling and of any intervening dependent value binders.
 */
sealed interface SourceShape {
    data class Parameter(val index: Int) : SourceShape
    data class Applied(val arguments: List<SourceShape?>) : SourceShape
    /** The checked type owns the propositions. Source calls also need the ordered public proof labels. */
    data class TotalContract(val requirements: List<String?>, val hasPostcondition: Boolean)
    data class Function(
        val parameters: List<SourceShape?>, val result: SourceShape?, val isProgram: Boolean = false,
        val totalContract: TotalContract? = null,
    ) : SourceShape
}

private fun applied(arguments: List<SourceShape?>): SourceShape.Applied? =
    if (arguments.any { it != null }) SourceShape.Applied(arguments) else null

/** Simultaneous substitution: a parameter in a replacement belongs to the caller. */
fun SourceShape?.substitute(arguments: List<SourceShape?>): SourceShape? = when (this) {
    null -> null
    is SourceShape.Parameter -> arguments.getOrNull(index)
    is SourceShape.Applied -> applied(this.arguments.map { it.substitute(arguments) })
    is SourceShape.Function -> copy(parameters = parameters.map { it.substitute(arguments) }, result = result.substitute(arguments))
}

fun SourceShape?.groupWidths(): List<Int> = buildList {
    var shape = this@groupWidths
    while (shape is SourceShape.Function) {
        add(shape.parameters.size)
        shape = shape.result
    }
}

fun SourceShape?.afterGroups(count: Int): SourceShape? {
    var shape = this
    for (index in 0 until count) shape = (shape as? SourceShape.Function)?.result ?: return null
    return shape
}

/** [alias] is a lexical lookup by the written, possibly qualified spelling. */
fun typeShape(ast: TypeAst, alias: (String) -> SourceShape?): SourceShape? =
    ShapeReader(alias).read(ast)

internal fun FunDecl.functionShape(alias: (String) -> SourceShape?): SourceShape.Function {
    // Additional declaration groups are synthetic Pi binders without their own arrow metadata.
    val tail = if (isTotal && parameterGroupSizes.isNotEmpty() && returnType is TypeAst.Pi)
        returnType.copy(parameterGroupSizes = parameterGroupSizes.drop(1)) else returnType
    return ShapeReader(alias).function(params, tail, !isTotal)
}

internal class ShapeReader(private val lookup: (String) -> SourceShape?) {
    private val bound = mutableSetOf<String>()

    private inline fun <T> scope(block: (MutableList<String>) -> T): T {
        val added = mutableListOf<String>()
        val result = block(added)
        added.forEach(bound::remove)
        return result
    }

    private fun bind(name: String?, added: MutableList<String>) {
        if (name != null && name != "_" && bound.add(name)) added.add(name)
    }

    fun function(
        params: List<Param>, result: TypeAst, program: Boolean, contract: SourceShape.TotalContract? = null,
    ): SourceShape.Function = scope { added ->
        val domains = params.map { parameter -> read(parameter.type).also { bind(parameter.name, added) } }
        SourceShape.Function(domains, read(result), program, contract)
    }

    /** A dictionary constructor has one field for each parent, method and law.
     * The method's own generic parameters are local to the field. */
    fun dictionary(declaration: FormalInterfaceDecl): SourceShape.Function = scope { added ->
        val domains = declaration.recordMembers().map { member ->
            val shape = when (member) {
                is FormalContextValMember -> read(member.type)
                is FormalFunMember -> {
                    val method = member.declaration
                    if (method.typeParams.isNotEmpty()) null
                    else if (method.params.isEmpty()) read(method.returnType)
                    else function(method.params, method.returnType, program = false)
                }
                is FormalProofMember, is UnsupportedFormalMember -> null
            }
            bind(member.declaredName(), added)
            shape
        }
        SourceShape.Function(domains, applied(declaration.typeParams.indices.map(SourceShape::Parameter)))
    }

    fun read(ast: TypeAst): SourceShape? = when (ast) {
        is TypeAst.Name -> if (ast.parts.first() in bound) null else lookup(ast.parts.joinToString("."))
        is TypeAst.App -> {
            val head = read(ast.callee)
            if (ast.isValueApplication || ast.args.isEmpty()) head else {
                val arguments = ast.args.map(::read)
                if (head == null) applied(arguments) else head.substitute(arguments)
            }
        }
        is TypeAst.Pi -> arrows(ast)
        is TypeAst.Callable -> {
            val contract = if (ast.isTotal && (ast.requirements.isNotEmpty() || ast.ensures.isNotEmpty())) {
                SourceShape.TotalContract(ast.requirements.map { it.proofName }, ast.ensures.isNotEmpty())
            } else null
            function(ast.params, ast.result, !ast.isTotal, contract)
        }
        else -> null
    }

    private fun arrows(ast: TypeAst.Pi): SourceShape? = scope { added ->
        if (ast.parameterGroupSizes.isEmpty()) return@scope null
        var tail: TypeAst = ast
        val groups = ast.parameterGroupSizes.map { width ->
            List(width) {
                val binder = tail as TypeAst.Pi
                tail = binder.codomain
                read(binder.domain).also { bind(binder.paramName, added) }
            }
        }
        groups.foldRight(read(tail)) { arguments, result -> SourceShape.Function(arguments, result) }
    }
}
