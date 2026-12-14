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
    private var complete = false
    private var hasRequirement = false
    private var exceptional: ExceptionalEnsures? = null
    val observesState: Boolean get() = exceptional != null
    val total: Boolean get() = complete && !observesState

    /** Delay this choice until the guarantees following #satisfies are also known. */
    fun failure(noThrow: Boolean): ExceptionalEnsures? = if (noThrow) null else exceptional

    fun requirement(span: SourceSpan) {
        if (complete) diagnostics.error("cannot add a precondition to a complete contract", span)
        hasRequirement = true
    }

    /** The label, phase and failure belong to the public view of this particular application. */
    data class Admission(val label: String?, val isStatic: Boolean, val failure: Expr?) {
        fun clause(predicate: Expr, span: SourceSpan): Requires =
            Requires(predicate, span, label, failure, isStatic, projectedEntry = true)
    }

    fun instantiate(
        protocol: Boolean, parameters: List<Param>, value: Expr, state: Expr?, admission: Admission?,
        span: SourceSpan, proof: ProofBlock?, imports: ContractImports,
    ): List<Contract> {
        if (protocol) {
            if (complete) diagnostics.error("only one #satisfies protocol is allowed per application", span)
            if (hasRequirement) diagnostics.error("cannot add a precondition to a complete contract", span)
            complete = true
        }
        if (parameters.any { it.isContext || it.isGhost || it.name == "_" }) {
            diagnostics.error("a contract requires named ordinary parameters in its application group", span)
            return emptyList()
        }
        val input = parameters.map<Param, Expr> { Expr.Name(it.name, span) }.reduceRightOrNull { first, rest ->
            Expr.Call(imports.projection("contractArgument", span), listOf(first, rest), span)
        } ?: Expr.UnitLiteral(span)
        fun projection(name: String, vararg actuals: Expr): Expr =
            Expr.Call(imports.projection(name, span), listOf(value, *actuals), span)
        if (!protocol && admission != null) {
            requirement(span)
            if (proof != null) diagnostics.error("an entry fragment cannot supply the caller's proof", span)
            return listOf(admission.clause(projection("fragmentEntry", input), span))
        }
        if (state != null) {
            check(protocol)
            fun frozen(expr: Expr): Expr = Expr.Call(Expr.Name("\$contractOld", span), listOf(expr), span)
            fun exit(name: String, payload: String): Expr = Expr.Call(imports.projection(name, span),
                listOf(frozen(value), input, frozen(state), Expr.Name(payload, span), state), span)
            exceptional = ExceptionalEnsures(exit("stateRaised", "error"), span)
            val entry = admission ?: Admission(null, isStatic = true, failure = null)
            return listOf(entry.clause(projection("stateEntry", input), span),
                Ensures(exit("stateReturned", "result"), span, proof))
        }
        val predicate = projection(if (protocol) "contractResult" else "fragmentResult", input, Expr.Name("result", span))
        val post = Ensures(predicate, span, proof)
        if (!protocol) return listOf(post)
        val entry = admission?.clause(projection("contractEntry", input), span)
            ?: Requires(projection("contractEntry", input), span, isStatic = true)
        return listOf(entry, post)
    }
}
