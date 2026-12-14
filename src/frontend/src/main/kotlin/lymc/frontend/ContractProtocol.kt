package lymc.frontend

import lymc.frontend.ast.*

/** Use ordinary private imports for the contract interpretation. Their aliases
 * cannot be spelled by source code or shadowed by user parameters. */
internal class ContractImports {
    private val used = linkedMapOf<String, ImportDecl>()
    val declarations: Collection<ImportDecl> get() = used.values

    fun projection(name: String, span: SourceSpan): Expr.Name {
        val alias = "\$$name"
        used.getOrPut(name) { ImportDecl("lym.program.semantics.$name", false, alias, span) }
        return Expr.Name(alias, span)
    }
}

/** The public protocol fixes the entry of one application. Keep projections as
 * ordinary typed calls, so each uses the original argument and return binder. */
internal class ContractProtocol(private val diagnostics: DiagnosticBag) {
    var complete = false
        private set
    private var hasRequirement = false

    fun requirement(span: SourceSpan) {
        if (complete) diagnostics.error("cannot add a precondition to a complete contract", span)
        hasRequirement = true
    }

    fun instantiate(
        protocol: Boolean, parameters: List<Param>, value: Expr, span: SourceSpan, proof: ProofBlock?, imports: ContractImports,
    ): List<Contract> {
        if (protocol) {
            if (complete) diagnostics.error("only one #satisfies protocol is allowed per application", span)
            if (hasRequirement) diagnostics.error("cannot add a precondition to a complete contract", span)
            complete = true
        }
        if (parameters.any { it.isContext || it.isGhost || it.name == "_" }) {
            diagnostics.error("a value contract requires named ordinary parameters in its application group", span)
            return emptyList()
        }
        val input = parameters.map<Param, Expr> { Expr.Name(it.name, span) }.reduceRightOrNull { first, rest ->
            Expr.Call(imports.projection("contractArgument", span), listOf(first, rest), span)
        } ?: Expr.UnitLiteral(span)
        fun projection(name: String, vararg actuals: Expr): Expr =
            Expr.Call(imports.projection(name, span), listOf(value, *actuals), span)
        val predicate = projection(if (protocol) "contractResult" else "fragmentResult", input, Expr.Name("result", span))
        val post = Ensures(predicate, span, proof)
        if (!protocol) return listOf(post)
        val entry = Requires(projection("contractEntry", input), span, isStatic = true)
        return listOf(entry, post)
    }
}
