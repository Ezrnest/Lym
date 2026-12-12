package lymc.core

class LymPositivityChecker(
    private val knownByName: Map<LName, CoreInductiveFamilyShape> = emptyMap(),
) {
    private lateinit var blockByName: Map<LName, UncheckedInductive>
    private lateinit var recursiveNames: Set<LName>
    private data class Parameter(val family: LName, val index: Int)
    private val positiveParameters = mutableSetOf<Parameter>()

    fun check(inductive: UncheckedInductive) {
        check(UncheckedInductiveBlock(listOf(inductive)))
    }

    fun check(block: UncheckedInductiveBlock) {
        blockByName = LinkedHashMap<LName, UncheckedInductive>(block.inductives.size).also { inductivesByName ->
            for (inductive in block.inductives) {
                inductivesByName[inductive.name] = inductive
            }
        }
        recursiveNames = blockByName.keys
        block.inductives.forEach { inductive ->
            inductive.constructors.forEach { constructor ->
                checkConstructor(inductive, constructor)
            }
        }
    }

    private fun checkConstructor(inductive: UncheckedInductive, constructor: UncheckedConstructor) {
        var current = constructor.type
        while (current is LymTerm.Pi) {
            checkStrictlyPositive(current.domain)
            current = current.codomain
        }
        if (current.headConst() != inductive.name) {
            throw CorePositivityException(
                "constructor ${constructor.name} must return inductive type ${inductive.name}, found ${current.renderDiagnostic()}",
            )
        }
    }

    private fun checkStrictlyPositive(term: LymTerm) {
        if (!term.containsAnyConst(recursiveNames)) return
        when (term) {
            is LymTerm.Pi -> {
                requireNoRecursiveOccurrence(term.domain, "function domain")
                checkStrictlyPositive(term.codomain)
            }
            is LymTerm.Lam -> {
                requireNoRecursiveOccurrence(term.domain, "lambda domain")
                checkStrictlyPositive(term.body)
            }
            is LymTerm.App -> checkPositiveApplication(term)
            is LymTerm.Const -> checkPositiveApplication(term)
            is LymTerm.Let -> {
                requireNoRecursiveOccurrence(term.type, "let type")
                requireNoRecursiveOccurrence(term.value, "let value")
                checkStrictlyPositive(term.body)
            }
            is LymTerm.Proj -> checkStrictlyPositive(term.target)
            is LymTerm.Sort,
            is LymTerm.BVar,
            is LymTerm.Literal,
            -> Unit
        }
    }

    private fun checkPositiveApplication(term: LymTerm) {
        val spine = term.applicationSpine()
        val headName = spine.head.headConst()
        if (headName != null && headName in recursiveNames) {
            val inductive = blockByName.getValue(headName)
            val arity = inductive.familyArity
            if (spine.arguments.size != arity) {
                throw CorePositivityException(
                    "recursive occurrence of $headName must be fully applied to $arity argument(s)",
                )
            }
            spine.arguments.forEach {
                requireNoRecursiveOccurrence(it, "recursive occurrence argument")
            }
            return
        }

        if (headName != null && headName in knownByName) {
            spine.arguments.forEachIndexed { index, argument ->
                if (!argument.containsAnyConst(recursiveNames)) return@forEachIndexed
                if (!isPositiveParameter(Parameter(headName, index))) {
                    throw CorePositivityException(
                        "recursive occurrence appears in a non-positive argument of $headName",
                    )
                }
                checkStrictlyPositive(argument)
            }
            return
        }

        throw CorePositivityException(
            "recursive occurrence appears under unsupported type constructor ${spine.head.renderDiagnostic()}",
        )
    }

    private fun requireNoRecursiveOccurrence(term: LymTerm, position: String) {
        val recursiveName = term.firstConstIn(recursiveNames) ?: return
        throw CorePositivityException("inductive $recursiveName occurs in a negative position: $position")
    }

    // A recursive container can pass its parameter to itself or another family in the
    // same block. Certify the entire reachable set together, never a partial cycle.
    private fun isPositiveParameter(root: Parameter): Boolean {
        if (root in positiveParameters) return true
        val pending = ArrayDeque(listOf(root))
        val seen = mutableSetOf<Parameter>()
        while (pending.isNotEmpty()) {
            val parameter = pending.removeLast()
            if (parameter in positiveParameters || !seen.add(parameter)) continue
            val family = knownByName[parameter.family] ?: return false
            if (parameter.index >= family.parameterCount) return false
            for (constructor in family.constructors) {
                val fields = constructor.telescope.parameters
                for (i in family.parameterCount until fields.size) {
                    if (!strictlyPositiveIn(fields[i].type, i - 1 - parameter.index, pending)) return false
                }
            }
        }
        positiveParameters.addAll(seen)
        return true
    }

    private fun strictlyPositiveIn(term: LymTerm, index: Int, pending: ArrayDeque<Parameter>): Boolean {
        if (term.maxLooseBVarIndex < index) return true
        return when (term) {
            is LymTerm.Pi -> !term.domain.usesOuterBinder(index) && strictlyPositiveIn(term.codomain, index + 1, pending)
            is LymTerm.Lam -> !term.domain.usesOuterBinder(index) && strictlyPositiveIn(term.body, index + 1, pending)
            is LymTerm.Let -> !term.type.usesOuterBinder(index) && !term.value.usesOuterBinder(index) &&
                strictlyPositiveIn(term.body, index + 1, pending)
            is LymTerm.App -> {
                val spine = term.applicationSpine()
                // A family parameter can itself be applied, as in the second field B(first) of Sigma.
                if (spine.head !is LymTerm.BVar && spine.head.usesOuterBinder(index)) return false
                for ((position, argument) in spine.arguments.withIndex()) {
                    if (!argument.usesOuterBinder(index)) continue
                    val owner = spine.head.headConst() ?: return false
                    pending.addLast(Parameter(owner, position))
                    if (!strictlyPositiveIn(argument, index, pending)) return false
                }
                true
            }
            is LymTerm.Proj -> !term.target.usesOuterBinder(index)
            is LymTerm.BVar, is LymTerm.Const, is LymTerm.Sort, is LymTerm.Literal -> true
        }
    }
}

class CorePositivityException(message: String) : RuntimeException(message)
