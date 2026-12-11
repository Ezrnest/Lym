package lymc.core

class LymPositivityChecker(
    knownInductives: Collection<CoreInductiveFamilyShape> = emptyList(),
) {
    private val knownByName: Map<LName, CoreInductiveFamilyShape> =
        LinkedHashMap<LName, CoreInductiveFamilyShape>(knownInductives.size).also { inductivesByName ->
            for (inductive in knownInductives) {
                inductivesByName[inductive.name] = inductive
            }
        }
    private lateinit var blockByName: Map<LName, UncheckedInductive>
    private lateinit var recursiveNames: Set<LName>
    private val positiveArgumentCache = mutableMapOf<LName, Set<Int>>()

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

        val knownInductive = headName?.let { blockByName[it] ?: knownByName[it] }
        if (knownInductive != null) {
            val positiveArguments = positiveArguments(knownInductive)
            spine.arguments.forEachIndexed { index, argument ->
                if (!argument.containsAnyConst(recursiveNames)) return@forEachIndexed
                if (index !in positiveArguments) {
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

    private fun positiveArguments(inductive: CoreInductiveFamilyShape): Set<Int> =
        positiveArgumentCache.getOrPut(inductive.name) {
            val binderCount = inductive.familyArity
            (0 until binderCount).filterTo(mutableSetOf()) { binderIndex ->
                isPositiveInConstructorFields(inductive, binderIndex)
            }
        }

    private fun isPositiveInConstructorFields(inductive: CoreInductiveFamilyShape, binderIndex: Int): Boolean {
        for (constructor in inductive.constructors) {
            val telescope = constructor.telescope
            val fieldCount = telescope.parameters.size - inductive.parameterCount
            for (fieldOffset in 0 until fieldCount) {
                val oldBinderIndex = inductive.parameterCount + fieldOffset
                val field = telescope.parameters[oldBinderIndex]
                val targetIndex = oldBinderIndex - 1 - binderIndex
                if (targetIndex >= 0 && hasBinderOccurrence(field.type, targetIndex, Polarity.POSITIVE)) {
                    return false
                }
            }
        }
        return true
    }

    private fun hasBinderOccurrence(term: LymTerm, targetIndex: Int, polarity: Polarity): Boolean {
        when (term) {
            is LymTerm.Sort -> return false
            is LymTerm.BVar -> return term.index == targetIndex && polarity == Polarity.NEGATIVE
            is LymTerm.Const -> {
                return false
            }
            is LymTerm.Pi -> {
                return hasBinderOccurrence(term.domain, targetIndex, polarity.flip()) ||
                    hasBinderOccurrence(term.codomain, targetIndex + 1, polarity)
            }
            is LymTerm.Lam -> {
                return hasBinderOccurrence(term.domain, targetIndex, polarity) ||
                    hasBinderOccurrence(term.body, targetIndex + 1, polarity)
            }
            is LymTerm.App -> {
                return hasBinderOccurrence(term.function, targetIndex, polarity) ||
                    hasBinderOccurrence(term.argument, targetIndex, polarity)
            }
            is LymTerm.Let -> {
                return hasBinderOccurrence(term.type, targetIndex, polarity) ||
                    hasBinderOccurrence(term.value, targetIndex, polarity) ||
                    hasBinderOccurrence(term.body, targetIndex + 1, polarity)
            }
            is LymTerm.Literal -> return false
            is LymTerm.Proj -> return hasBinderOccurrence(term.target, targetIndex, polarity)
        }
    }

    private enum class Polarity {
        POSITIVE,
        NEGATIVE,
        ;

        fun flip(): Polarity = when (this) {
            POSITIVE -> NEGATIVE
            NEGATIVE -> POSITIVE
        }
    }
}

class CorePositivityException(message: String) : RuntimeException(message)
