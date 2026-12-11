package lymc.core

/** Checked formation, introduction and restricted elimination rules for one source-declared quotient. */
internal class CoreQuotientPrimitives private constructor(
    val type: LDeclaration,
    val make: LDeclaration,
    val lift: LDeclaration,
    val ind: LDeclaration,
) {
    val declarations = listOf(type, make, lift, ind)

    fun installedIn(environment: Map<LName, LDeclaration>): Boolean =
        declarations.all { environment[it.name] === it }

    fun sameRegistration(other: CoreQuotientPrimitives): Boolean =
        type === other.type && make === other.make && lift === other.lift && ind === other.ind

    fun representative(term: LymTerm): LymTerm? {
        val (head, args) = term.applicationSpine()
        return args.lastOrNull()?.takeIf {
            head is LymTerm.Const && head.name == make.name && head.levels.size == 1 && args.size == makeArity
        }
    }

    /** In Prop, quotient induction can recover an erased proof of the carrier. */
    fun erasedRepresentative(level: CoreLevel, carrier: LymTerm, relation: LymTerm, value: LymTerm): LymTerm {
        val quotient = LymTerm.Const(type.name, listOf(level)).apps(listOf(carrier, relation))
        val motive = LymTerm.Lam("q", quotient, carrier.shift(1))
        val onRepresentative = LymTerm.Lam("a", carrier, LymTerm.BVar(0))
        return LymTerm.Const(ind.name, listOf(level)).apps(listOf(carrier, relation, motive, onRepresentative, value))
    }

    companion object {
        const val ruleId = "quotient.lift-mk.v1"
        const val makeArity = 3
        const val liftArity = 6
        const val liftFunction = 3
        const val liftTarget = 5

        fun generate(signature: UncheckedDeclaration): CoreQuotientPrimitives {
            val uId = signature.universeParameters.singleOrNull()
                ?: throw CoreKernelException("a quotient declaration needs one universe parameter")
            if (uId < 0 || signature.trusted || signature.value != null ||
                signature.type != quotientSignature(universeParam(uId)) { sort(universeParam(uId)) }
            ) {
                throw CoreKernelException("a quotient must have type (A: Sort u) -> (R: A -> A -> Prop) -> Sort u")
            }
            val type = checkedDeclaration(signature.name, signature.type, transparency = CoreTransparency.OPAQUE,
                universeParameters = listOf(uId), origin = LDeclarationOrigin.KERNEL_GENERATED)
            return generateOperations(type)
        }

        /** The bundled-module reader binds the rule to the exact decoded declarations. */
        fun restore(name: LName, declarations: Map<LName, LDeclaration>): CoreQuotientPrimitives? {
            val type = declarations[name] ?: return null
            val expected = generate(UncheckedDeclaration(name, type.type, universeParameters = type.universeParameters))
            val restored = expected.declarations.map { declarations[it.name]?.takeIf { actual -> actual == it } ?: return null }
            return CoreQuotientPrimitives(restored[0], restored[1], restored[2], restored[3])
        }

        private fun quotientSignature(u: CoreLevel, body: LccTermScope.() -> LymTerm): LymTerm = lccTerm {
            pi("A", sort(u)) { pi("R", "A".v to ("A".v to prop), body) }
        }

        // Respectfulness uses predicate transport, so the kernel rules have no library equality dependency.
        private fun generateOperations(type: LDeclaration): CoreQuotientPrimitives {
            val uId = type.universeParameters.single()
            val vId = if (uId == 0) 1 else 0
            val u = universeParam(uId)
            val v = universeParam(vId)
            fun operation(name: String, levels: List<Int>, body: LccTermScope.() -> LymTerm) =
                checkedDeclaration(type.name.child(name), quotientSignature(u, body), transparency = CoreTransparency.OPAQUE,
                    universeParameters = levels, origin = LDeclarationOrigin.KERNEL_GENERATED)
            fun LccTermScope.quot() = const(type.name, u)("A".v, "R".v)
            val make = operation("mk", listOf(uId)) { "A".v to quot() }
            val lift = operation("lift", listOf(uId, vId)) {
                pi("B", sort(v)) {
                    pi("f", "A".v to "B".v) {
                        val respect = pi("a", "A".v) {
                            pi("b", "A".v) {
                                pi("related", "R".v("a".v, "b".v)) {
                                    pi("P", "B".v to prop) {
                                        "P".v("f".v("a".v)) to "P".v("f".v("b".v))
                                    }
                                }
                            }
                        }
                        respect to (quot() to "B".v)
                    }
                }
            }
            val ind = operation("ind", listOf(uId)) {
                pi("P", quot() to prop) {
                    val onRepresentative = pi("a", "A".v) {
                        "P".v(const(make.name, u)("A".v, "R".v, "a".v))
                    }
                    pi("onRepresentative", onRepresentative) {
                        pi("q", quot()) { "P".v("q".v) }
                    }
                }
            }
            return CoreQuotientPrimitives(type, make, lift, ind)
        }
    }
}
