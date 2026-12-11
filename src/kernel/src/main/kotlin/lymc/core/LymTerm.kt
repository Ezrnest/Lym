package lymc.core

/**
 * Kernel-facing proof/program term.
 *
 * This AST follows Lym's minimal core design: equality, reflexivity, equality
 * eliminators, and inductive recursors are expressed through declarations and
 * applications instead of dedicated term nodes.
 */
sealed interface LymTerm {
    /** Largest variable index relative to this term's root, ignoring variables
     * bound inside the term, or `-1` when there are no free variables. */
    val maxLooseBVarIndex: Int

    /**
     * Largest universe parameter id occurring in this term, or `-1` when the
     * term is universe-monomorphic.
     */
    val maxUniverseParameterId: Int

    /**
     * Number of direct child terms.
     *
     * This is a structural count only; universe levels, names, literal payloads,
     * and binder hints are not term children.
     */
    val childCount: Int

    /**
     * Returns a direct child by structural index, or null when the index is out
     * of range.
     */
    fun childAt(index: Int): LymTerm?

    /**
     * Visits direct child terms with their structural index and role name.
     *
     * Role names are stable debug labels such as `function`, `argument`,
     * `domain`, `codomain`, `body`, `type`, `value`, and `target`.
     */
    fun forEachChildIndexed(visit: (index: Int, role: String, child: LymTerm) -> Unit)

    /**
     * Visits direct child terms without allocating an intermediate child list.
     *
     * The traversal is structural only: it does not cross into universe levels,
     * literal payloads, names, or binder hints. Recursive traversal can be built
     * by calling this method from the visitor.
     */
    fun forEachChild(visit: (LymTerm) -> Unit) =
        forEachChildIndexed { _, _, child -> visit(child) }

    /**
     * Folds this term and all recursive subterms in pre-order.
     *
     * This is a low-level structural fold. It does not perform normalization,
     * substitution, binder opening, or any environment lookup.
     */
    fun <R> fold(initial: R, combine: (R, LymTerm) -> R): R {
        var result = combine(initial, this)
        forEachChild { child ->
            result = child.fold(result, combine)
        }
        return result
    }

    /**
     * De Bruijn bound variable.
     *
     * A bound variable does not store its source name as identity. It points into
     * the local `CoreContext`: index `0` is the nearest binder, index `1` is the
     * next outer binder, and so on.
     *
     * Example: in the body of `Pi x : Nat. Pi y : Nat. ...`, `BVar(0, "y")`
     * refers to `y`, while `BVar(1, "x")` refers to `x`.
     *
     * @property index de Bruijn index into the current local context.
     */
    data class BVar(val index: Int) : LymTerm {
        override val maxLooseBVarIndex: Int get() = index
        override val maxUniverseParameterId: Int get() = -1
        override val childCount: Int get() = 0

        /** Source/debug name ignored by data-class equality and hashing. */
        var nameHint: String? = null
            private set

        constructor(index: Int, nameHint: String?) : this(index) {
            this.nameHint = nameHint?.takeIf { it.isNotEmpty() }
        }

        override fun childAt(index: Int): LymTerm? =
            null

        override fun forEachChildIndexed(visit: (index: Int, role: String, child: LymTerm) -> Unit) {
        }

        init {
            require(index >= 0) { "de Bruijn index must be non-negative" }
        }
    }

    /**
     * Universe sort.
     *
     * `Sort 0` is `Prop`; `Sort (u + 1)` is `Type u`. The level is a meta-free
     * `CoreLevel`, so solver state cannot enter the kernel term.
     *
     * Examples: `Sort(Fixed(0))` renders as `Prop`; `type(0)` builds
     * `Sort(Succ(Fixed(0)))`, the core representation of `Type 0`.
     *
     * @property level universe level of the sort.
     */
    data class Sort(val level: CoreLevel) : LymTerm {
        override val maxLooseBVarIndex: Int get() = -1
        override val maxUniverseParameterId: Int = level.maxParameterId
        override val childCount: Int get() = 0

        override fun childAt(index: Int): LymTerm? =
            null

        override fun forEachChildIndexed(visit: (index: Int, role: String, child: LymTerm) -> Unit) {
        }
    }

    /**
     * Global declaration reference.
     *
     * Constants name declarations, constructors, axioms, or later library
     * definitions stored in the checked environment. Universe arguments are
     * explicit at the kernel boundary; a polymorphic declaration with arity `n`
     * must be referenced with exactly `n` levels.
     *
     * Examples: `Const(LName("lym.core.Zero"))` is a monomorphic constructor reference;
     * `Const(LName("lym.core.List"), listOf(Fixed(0)))` references `lym.core.List.{0}`.
     *
     * @property name checked environment declaration name.
     * @property levels explicit universe arguments for declaration parameters.
     */
    class Const(val name: LName, levels: List<CoreLevel> = emptyList()) : LymTerm {
        val levels: List<CoreLevel> = java.util.List.copyOf(levels)

        override val maxLooseBVarIndex: Int get() = -1
        override val maxUniverseParameterId: Int =
            this.levels.maxOfOrNull { it.maxParameterId } ?: -1

        override val childCount: Int get() = 0

        override fun childAt(index: Int): LymTerm? =
            null

        override fun forEachChildIndexed(visit: (index: Int, role: String, child: LymTerm) -> Unit) {
        }

        fun copy(name: LName = this.name, levels: List<CoreLevel> = this.levels): Const = Const(name, levels)

        override fun equals(other: Any?): Boolean =
            this === other || other is Const && name == other.name && levels == other.levels

        override fun hashCode(): Int = 31 * name.hashCode() + levels.hashCode()

        override fun toString(): String = "Const(name=$name, levels=$levels)"
    }

    /**
     * Function application.
     *
     * The kernel infers `function`, checks `argument` against the function
     * domain, then substitutes the argument into the dependent codomain.
     *
     * Example: `App(Const(LName("lym.core.Succ")), Const(LName("lym.core.Zero")))` represents `Succ Zero`.
     *
     * @property function term expected to infer to a `Pi` type.
     * @property argument value passed to the function.
     */
    data class App(val function: LymTerm, val argument: LymTerm) : LymTerm {
        override val maxLooseBVarIndex: Int =
            maxOf(function.maxLooseBVarIndex, argument.maxLooseBVarIndex)
        override val maxUniverseParameterId: Int =
            maxOf(function.maxUniverseParameterId, argument.maxUniverseParameterId)

        override val childCount: Int get() = 2

        override fun childAt(index: Int): LymTerm? =
            when (index) {
                0 -> function
                1 -> argument
                else -> null
            }

        override fun forEachChildIndexed(visit: (index: Int, role: String, child: LymTerm) -> Unit) {
            visit(0, "function", function)
            visit(1, "argument", argument)
        }
    }

    /**
     * Dependent function type.
     *
     * `Pi` represents both ordinary function types and dependent products. The
     * codomain is scoped under one additional binder, so `BVar(0, nameHint)`
     * refers to the newly bound parameter inside `codomain`.
     *
     * Example: `Pi("x", Const(LName("lym.core.Nat")), App(Const(LName("P")), BVar(0, "x")))`
     * represents `(x : Nat) -> P x`.
     *
     * @property domain parameter type.
     * @property codomain result type, scoped under the parameter binder.
     */
    data class Pi(val domain: LymTerm, val codomain: LymTerm) : LymTerm {
        override val maxLooseBVarIndex: Int =
            maxOf(domain.maxLooseBVarIndex, codomain.maxLooseBVarIndex - 1)
        override val maxUniverseParameterId: Int =
            maxOf(domain.maxUniverseParameterId, codomain.maxUniverseParameterId)

        override val childCount: Int get() = 2

        /** Source/debug binder name ignored by data-class equality and hashing. */
        var nameHint: String? = null
            private set

        constructor(nameHint: String?, domain: LymTerm, codomain: LymTerm) : this(domain, codomain) {
            this.nameHint = nameHint?.takeIf { it.isNotEmpty() }
        }

        override fun childAt(index: Int): LymTerm? =
            when (index) {
                0 -> domain
                1 -> codomain
                else -> null
            }

        override fun forEachChildIndexed(visit: (index: Int, role: String, child: LymTerm) -> Unit) {
            visit(0, "domain", domain)
            visit(1, "codomain", codomain)
        }
    }

    /**
     * Lambda abstraction.
     *
     * A lambda introduces one local binder in `body`. The binder has explicit
     * type `domain`; the inferred type of the lambda is a matching `Pi`.
     *
     * Example: `Lam("x", Const(LName("lym.core.Nat")), BVar(0, "x"))` represents
     * `lambda x : Nat. x`.
     *
     * @property domain parameter type annotation.
     * @property body function body, scoped under the parameter binder.
     */
    data class Lam(val domain: LymTerm, val body: LymTerm) : LymTerm {
        override val maxLooseBVarIndex: Int =
            maxOf(domain.maxLooseBVarIndex, body.maxLooseBVarIndex - 1)
        override val maxUniverseParameterId: Int =
            maxOf(domain.maxUniverseParameterId, body.maxUniverseParameterId)

        override val childCount: Int get() = 2

        /** Source/debug binder name ignored by data-class equality and hashing. */
        var nameHint: String? = null
            private set

        constructor(nameHint: String?, domain: LymTerm, body: LymTerm) : this(domain, body) {
            this.nameHint = nameHint?.takeIf { it.isNotEmpty() }
        }

        override fun childAt(index: Int): LymTerm? =
            when (index) {
                0 -> domain
                1 -> body
                else -> null
            }

        override fun forEachChildIndexed(visit: (index: Int, role: String, child: LymTerm) -> Unit) {
            visit(0, "domain", domain)
            visit(1, "body", body)
        }
    }

    /**
     * Local let binding with explicit value type.
     *
     * The kernel checks `value : type`, then infers `body` in a context extended
     * by one local binding. Reduction substitutes `value` into `body` (zeta).
     *
     * Example: `Let("n", Const(LName("lym.core.Nat")), Const(LName("lym.core.Zero")), BVar(0, "n"))`
     * represents `let n : Nat = Zero in n`.
     *
     * @property type declared type of the local value.
     * @property value term assigned to the local binding.
     * @property body term scoped under the local binding.
     */
    data class Let(val type: LymTerm, val value: LymTerm, val body: LymTerm) : LymTerm {
        override val maxLooseBVarIndex: Int =
            maxOf(type.maxLooseBVarIndex, value.maxLooseBVarIndex, body.maxLooseBVarIndex - 1)
        override val maxUniverseParameterId: Int =
            maxOf(type.maxUniverseParameterId, value.maxUniverseParameterId, body.maxUniverseParameterId)

        override val childCount: Int get() = 3

        /** Source/debug local binding name ignored by data-class equality and hashing. */
        var nameHint: String? = null
            private set

        var bindingOrigin: CoreBindingOrigin? = null
            private set

        constructor(nameHint: String?, type: LymTerm, value: LymTerm, body: LymTerm) : this(type, value, body) {
            this.nameHint = nameHint?.takeIf { it.isNotEmpty() }
        }

        constructor(nameHint: String?, type: LymTerm, value: LymTerm, body: LymTerm, origin: CoreBindingOrigin?) :
            this(nameHint, type, value, body) {
            bindingOrigin = origin
        }

        override fun childAt(index: Int): LymTerm? =
            when (index) {
                0 -> type
                1 -> value
                2 -> body
                else -> null
            }

        override fun forEachChildIndexed(visit: (index: Int, role: String, child: LymTerm) -> Unit) {
            visit(0, "type", type)
            visit(1, "value", value)
            visit(2, "body", body)
        }
    }

    /**
     * Literal value embedded directly in core syntax.
     *
     * Literals are not desugared to synthetic constants. Their types are supplied
     * by primitive/prelude declarations such as `Int` and `String`.
     *
     * `Literal(IntValue(42.toBigInteger()))` has type `Int`.
     *
     * @property value literal payload.
     */
    data class Literal(val value: CoreLiteral) : LymTerm {
        override val maxLooseBVarIndex: Int get() = -1
        override val maxUniverseParameterId: Int get() = -1

        override val childCount: Int get() = 0

        override fun childAt(index: Int): LymTerm? =
            null

        override fun forEachChildIndexed(visit: (index: Int, role: String, child: LymTerm) -> Unit) {
        }
    }

    /**
     * Projection from a structure-like value.
     *
     * Projection is kept as a compact term node for field access. Typing and
     * computation resolve the checked projection declaration
     * `structureName.fieldName` and then continue as ordinary application.
     *
     * Example: `Proj("Pair", "first", pairValue)` represents `pairValue.first`
     * and resolves the projection declaration `Pair.first`.
     *
     * @property structureName owning structure or record-like declaration name.
     * @property fieldName projected field name.
     * @property target value being projected from.
     */
    data class Proj(val structureName: LName, val fieldName: String, val target: LymTerm) : LymTerm {
        override val maxLooseBVarIndex: Int = target.maxLooseBVarIndex
        override val maxUniverseParameterId: Int = target.maxUniverseParameterId

        override val childCount: Int get() = 1

        override fun childAt(index: Int): LymTerm? =
            when (index) {
                0 -> target
                else -> null
            }

        override fun forEachChildIndexed(visit: (index: Int, role: String, child: LymTerm) -> Unit) {
            visit(0, "target", target)
        }
    }
}
