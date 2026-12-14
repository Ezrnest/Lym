package lymc.elab

import java.math.BigInteger
import lymc.core.CoreContext
import lymc.core.CoreKernelException
import lymc.core.CoreLevel
import lymc.core.CoreLiteral
import lymc.core.CorePrelude
import lymc.core.CoreTypeQueries
import lymc.core.LName
import lymc.core.LymTerm
import lymc.core.bound
import lymc.core.level
import lymc.core.outerBinders
import lymc.core.payloadWords
import lymc.core.termDependencies
import lymc.core.weaken
import lymc.elab.proof.LocalTypeCandidate
import lymc.elab.proof.LocalTypeMatch
import lymc.elab.proof.MatchedRule
import lymc.elab.proof.ProofProgress
import lymc.elab.proof.RulePreview
import lymc.elab.proof.SourceProofPlan
import lymc.elab.proof.SourceTermQuery
import lymc.elab.proof.proofApplicationName
import lymc.elab.proof.proofBinderName
import lymc.elab.proof.proofGoalName
import lymc.elab.proof.proofLocalMatchName
import lymc.elab.proof.proofPreviewName
import lymc.elab.proof.proofRuleMatchName
import lymc.frontend.SourceSpan
import lymc.signature.proofReferenceName

private val termFamily = LName("lym.proof.plan.ProofTerm")
private val localFamily = LName("lym.proof.plan.ProofLocal")
private val originFamily = LName("lym.proof.plan.ProofLocalOrigin")
private val requirementFamily = LName("lym.proof.plan.ProofRequirement")
private val dependencyFamily = LName("lym.proof.plan.ProofDependency")
private val listFamily = LName("lym.core.List")
private val optionFamily = LName("lym.core.Option")

/** Projects the checked telescope and syntax of one actual goal into ordinary Prelude data. */
internal class SourceProofGoal(
    private val queries: CoreTypeQueries,
    private val visibleName: (LName) -> LName?,
    private val evaluator: SourceProofPlan,
    private val span: SourceSpan,
    private val recordField: (LymTerm, String) -> ResolvedProjection?,
) {
    private fun charge(work: Int) = evaluator.chargeGeneration(work)
    private val constructors = mutableMapOf<Pair<LName, String>, LName>()

    private class Binder(
        val context: CoreContext, val variable: Int, val name: String?, val domain: LymTerm, val expected: LymTerm,
    )

    inner class Step(
        private val goal: ProofProgress.Open<LogicScope>, private val resolveAt: (Int, CoreContext) -> LymTerm,
        private val allocate: (CoreContext, LymTerm) -> Pair<Int, LymTerm>,
    ) {
        private val scope = goal.scope
        private val binders = ArrayDeque<Binder>()
        private val termContext get() = binders.lastOrNull()?.context ?: scope.context
        private fun resolve(index: Int) = resolveAt(index, termContext)
        private val positions = scope.proofBindingPositions().also { charge(scope.bindings.size) }
        private val candidates = positions.map(scope::valueAt)
        private val references = positions.zip(candidates.map(::newReference)).toMap()
        val localTypes by lazy(LazyThreadSafetyMode.NONE) {
            positions.zip(candidates).map { (position, term) ->
                charge(1)
                LocalTypeCandidate(term, scope.bindings[position].type.weaken(scope.bindings.size - position))
            }
        }

        // Queries run in the caller's ordinary logical environment, even if a published tactic
        // is evaluating private helper equations in a separate implementation environment.
        fun openBinder(index: Int): LymTerm {
            charge(1)
            val parent = termContext
            fun enter(kind: String, name: String?, domain: LymTerm, body: LymTerm, expected: LymTerm): LymTerm {
                val context = parent.extend(name, domain)
                val (slot, variable) = newSlot(context, bound(0, name))
                val outer = referenceAt(parent, domain)
                binders.addLast(Binder(context, slot, name, domain, expected))
                return data(proofBinderName, kind, outer, variable, referenceAt(context, body))
            }
            val opened = when (val binder = queries.whnf(parent, resolve(index))) {
                is LymTerm.Pi -> enter("pi", binder.nameHint, binder.domain, binder.codomain, binder)
                is LymTerm.Lam -> enter("lambda", binder.nameHint, binder.domain, binder.body, queries.infer(parent, binder))
                else -> null
            }
            return option(proofBinderName, opened)
        }

        fun closeBinder(variable: Int, body: Int): LymTerm {
            charge(1)
            val binder = binders.lastOrNull()?.takeIf { it.variable == variable }
                ?: throw InvalidTacticReference(span, "closeBinder requires the variable of the innermost open binder")
            val result = LymTerm.Lam(binder.name, binder.domain, resolve(body))
            binders.removeLast()
            val parent = termContext
            val checked = checkedConstruction(result) { queries.checkTerm(parent, result, binder.expected) }
            return option(proofReferenceName, checked?.let { referenceAt(parent, it) })
        }

        fun requireGoal() {
            if (binders.isNotEmpty()) throw InvalidTacticReference(span, "close the open term binder before a proof action")
        }

        private inline fun checkedConstruction(term: LymTerm, check: () -> Unit): LymTerm? = try {
            check()
            term
        } catch (error: CoreKernelException) {
            if (error.missingDeclaration != null || evaluator.exhaustion != null) throw error
            null
        }

        /** Inspect one application as written. Do not expose hidden fields or locals from an inferred type. */
        private fun visibleApplication(index: Int): LymTerm.App? {
            val term = resolve(index) as? LymTerm.App ?: return null
            evaluator.chargeInspection(term)
            if (termDependencies(term, null).any { visibleName(it) == null }) return null
            for (slot in term.outerBinders()) {
                val position = termContext.size - 1 - slot
                if (position < scope.context.size && position !in references) return null
            }
            return term
        }

        fun queryTerm(query: SourceTermQuery): LymTerm {
            charge(1)
            val context = termContext
            val term = when (query) {
                SourceTermQuery.Target -> return option(proofReferenceName, reference(goal.goal.proposition))
                is SourceTermQuery.Natural -> query.value?.let(CorePrelude::natLiteral)
                is SourceTermQuery.TypeOf -> queries.infer(context, resolve(query.term))
                is SourceTermQuery.FunctionOf -> visibleApplication(query.application)?.function
                is SourceTermQuery.ArgumentOf -> visibleApplication(query.application)?.argument
                is SourceTermQuery.Project -> {
                    val receiver = resolve(query.receiver)
                    val owner = queries.whnf(context, queries.infer(context, receiver))
                    recordField(owner, query.field)?.apply(receiver)?.also { queries.infer(context, it) }
                }
                is SourceTermQuery.Apply -> {
                    val function = resolve(query.function)
                    charge(query.arguments.size)
                    // Resolve every handle before trying the application. An expired handle
                    // is an error even if an earlier argument already has the wrong type.
                    val application = query.arguments.fold(function) { head, slot -> LymTerm.App(head, resolve(slot)) }
                    checkedConstruction(application) { queries.infer(context, application) }
                }
            }
            return option(proofReferenceName, term?.let { referenceAt(context, it) })
        }

        fun sameHeadForm(left: Int, right: Int): LymTerm {
            charge(1)
            val context = termContext
            val a = queries.whnf(context, resolve(left))
            val b = queries.whnf(context, resolve(right))
            evaluator.chargeInspection(a)
            evaluator.chargeInspection(b)
            return LymTerm.Const(if (queries.hasSameStructure(a, b)) trueConstructor else falseConstructor)
        }

        fun sameTerm(left: Int, right: Int): LymTerm {
            charge(1)
            val context = termContext
            val a = resolve(left)
            val b = resolve(right)
            val type = queries.infer(context, a)
            val same = queries.isTypeDefEq(context, type, queries.infer(context, b)) &&
                queries.isDefEq(context, type, a, b)
            return LymTerm.Const(if (same) trueConstructor else falseConstructor)
        }

        fun view(): LymTerm {
            val aliases = scope.proofBindingAliases()
            val locals = positions.map { position ->
                val binding = scope.bindings[position]
                val name = binding.nameHint?.takeUnless { it.startsWith('$') } ?: aliases[position]
                val origin = scope.inductionOrigin(position)?.let { induction ->
                    val field = option(proofReferenceName, references[induction.fieldPosition])
                    data(originFamily, "inductionHypothesis", declaration(induction.constructor), natural(induction.fieldOffset + 1), field)
                } ?: data(originFamily, "ordinary")
                data(localFamily, "binding", bindingName(name), project(binding.type, position, references),
                    references.getValue(position), origin)
            }
            val target = project(goal.goal.proposition, scope.bindings.size, references)
            return data(proofGoalName, "view", target, list(localFamily, locals), natural(goal.count), natural(goal.position),
                option(termFamily, scope.proofBranch?.let(::declaration)))
        }

        fun preview(application: RulePreview?, detailed: Boolean): LymTerm =
            if (detailed) option(proofPreviewName, application?.let(::detailedView))
            else option(proofApplicationName, application?.let(::applicationView))

        fun ruleMatches(found: List<MatchedRule>): LymTerm = list(proofRuleMatchName, found.map { match ->
            data(proofRuleMatchName, "matched", natural(match.groupPosition), natural(match.memberPosition),
                reference(match.reference), detailedView(match.preview))
        })

        private fun detailedView(application: RulePreview): LymTerm {
            val dependencies = application.dependencies.map { edge ->
                data(dependencyFamily, "requires", natural(edge.position), natural(edge.prerequisite))
            }
            return data(proofPreviewName, "details", applicationView(application), list(dependencyFamily, dependencies))
        }

        private fun applicationView(application: RulePreview): LymTerm {
            val inferred = application.inferred.map { term -> project(term, scope.bindings.size, references) }
            val missing = application.missing.map { requirement ->
                val member = when (requirement.kind) {
                    RulePreview.Kind.ARGUMENT -> "argument"
                    RulePreview.Kind.PREMISE -> "premise"
                    RulePreview.Kind.UNKNOWN -> "unknown"
                }
                val domain = project(requirement.domain, scope.bindings.size + requirement.extraBindings, references)
                data(requirementFamily, member, bindingName(requirement.name), domain)
            }
            return data(proofApplicationName, "matched", list(termFamily, inferred),
                list(requirementFamily, missing), natural(application.unresolvedUniverses))
        }

        fun matches(found: List<LocalTypeMatch>): LymTerm = list(proofLocalMatchName, found.map { match ->
            data(proofLocalMatchName, "matched", reference(match.evidence), list(proofReferenceName, match.inferredArguments.map(::reference)))
        })

        private fun reference(term: LymTerm): LymTerm =
            scope.localPosition(term)?.let(references::get) ?: newReference(term)

        private fun referenceAt(context: CoreContext, term: LymTerm): LymTerm =
            if (context === scope.context) reference(term) else newSlot(context, term).second

        private fun newReference(term: LymTerm): LymTerm = newSlot(scope.context, term).second

        private fun newSlot(context: CoreContext, term: LymTerm): Pair<Int, LymTerm> {
            charge(1)
            return allocate(context, term)
        }
    }

    private fun bindingName(name: String?): LymTerm = text(name?.takeUnless { it.startsWith('$') } ?: "_")

    private class Pending(val constructor: String, val children: List<LymTerm>) {
        val results = ArrayList<LymTerm>(children.size)
        fun next(): LymTerm? = children.getOrNull(results.size)
    }

    private fun project(root: LymTerm, binderCount: Int, references: Map<Int, LymTerm>): LymTerm {
        var term = root
        val pending = ArrayDeque<Pending>()
        while (true) {
            charge(1)
            val composite = when (term) {
                is LymTerm.Pi -> Pending("binder", listOf(term.domain))
                is LymTerm.App -> application(term)
                is LymTerm.Proj -> Pending("application", listOf(LymTerm.Const(term.structureName.child(term.fieldName)), term.target))
                else -> null
            }
            if (composite != null) {
                pending.addLast(composite)
                term = composite.children.first()
                continue
            }

            var value = when (term) {
                is LymTerm.Const -> declaration(term.name)
                is LymTerm.BVar -> references[binderCount - 1 - term.index]?.let { data(termFamily, "local", it) }
                    ?: data(termFamily, "opaque")
                is LymTerm.Sort -> data(termFamily, "sort")
                is LymTerm.Literal -> {
                    charge(term.value.payloadWords())
                    when (term.value) {
                        is CoreLiteral.NatValue -> data(termFamily, "natural", term)
                        is CoreLiteral.TextValue -> data(termFamily, "text", term)
                        else -> data(termFamily, "opaque")
                    }
                }
                else -> data(termFamily, "opaque")
            }
            while (true) {
                val parent = pending.lastOrNull() ?: return value
                parent.results.add(value)
                val child = parent.next()
                if (child != null) {
                    term = child
                    break
                }
                pending.removeLast()
                value = if (parent.constructor == "application") {
                    data(termFamily, "application", parent.results.first(), list(termFamily, parent.results.subList(1, parent.results.size)))
                } else data(termFamily, parent.constructor, *parent.results.toTypedArray())
            }
        }
    }

    private fun application(term: LymTerm.App): Pending {
        val arguments = ArrayList<LymTerm>()
        var head: LymTerm = term
        while (head is LymTerm.App) {
            charge(1)
            arguments.add(head.argument)
            head = head.function
        }
        if ((head as? LymTerm.Const)?.name == CorePrelude.EQ && arguments.size == 3) {
            return Pending("equality", listOf(arguments[1], arguments[0]))
        }
        arguments.add(head)
        arguments.reverse()
        return Pending("application", arguments)
    }

    private fun declaration(name: LName): LymTerm {
        val source = visibleName(name) ?: return data(termFamily, "opaque")
        if (queries.environment.lookup(name) == null) return data(termFamily, "opaque")
        val display = source.value.split('.').filterNot { it.startsWith("\$private") }.joinToString(".")
        return data(termFamily, "declaration", text(display))
    }

    private fun list(type: LName, elements: List<LymTerm>): LymTerm {
        val parameter = LymTerm.Const(type)
        var result = construct(listFamily, "nil", listOf(level(0)), listOf(parameter))
        for (element in elements.asReversed()) result = construct(listFamily, "cons", listOf(level(0)), listOf(parameter, element, result))
        return result
    }

    private fun option(type: LName, value: LymTerm?): LymTerm =
        construct(optionFamily, if (value == null) "none" else "some", listOf(level(0)), listOfNotNull(LymTerm.Const(type), value))

    private fun data(family: LName, member: String, vararg fields: LymTerm): LymTerm = construct(family, member, emptyList(), fields.asList())

    private fun construct(family: LName, member: String, levels: List<CoreLevel>, fields: List<LymTerm>): LymTerm {
        charge(1 + fields.size)
        val constructor = constructors.getOrPut(family to member) {
            val name = family.child(member)
            queries.environment.lookupInductive(family)?.constructors?.singleOrNull { it.name == name }?.name
                ?: throw CoreKernelException("source tactics need the checked Prelude constructor '$name'")
        }
        return fields.fold(LymTerm.Const(constructor, levels) as LymTerm, LymTerm::App)
    }

    private fun natural(value: Int): LymTerm.Literal = CorePrelude.natLiteral(BigInteger.valueOf(value.toLong()))

    private fun text(value: String): LymTerm.Literal = CorePrelude.textLiteral(value).also { charge(it.value.payloadWords()) }
}
