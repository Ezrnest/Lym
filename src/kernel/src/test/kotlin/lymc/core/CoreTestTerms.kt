package lymc.core

internal val LccTermScope.nat: LymTerm get() = const(CorePrelude.NAT)
internal val LccTermScope.zero: LymTerm get() = const(CorePrelude.ZERO)
internal fun LccTermScope.succ(value: LymTerm): LymTerm = const(CorePrelude.SUCC)(value)
internal fun compactNat(value: Int): LymTerm.Literal = CorePrelude.natLiteral(value)

internal fun kernelWithNat(): LymKernel = LymKernel.create().apply {
    val natType = LymTerm.Const(CorePrelude.NAT)
    checkInductive(lccInductive(CorePrelude.NAT.value, type(0)) {
        constructor(CorePrelude.ZERO.value, natType)
        constructor(CorePrelude.SUCC.value, LymTerm.Pi("predecessor", natType, natType))
    })
    val family = checkNotNull(environment.lookupInductive(CorePrelude.NAT))
    registerNatPrimitives(family, family.constructors[0], family.constructors[1])
}

internal fun LymKernel.installTestIntegerFamily() {
    val name = CorePrelude.INT
    val signedConstructor = LymTerm.Pi("magnitude", LymTerm.Const(CorePrelude.NAT), LymTerm.Const(name))
    checkInductive(lccInductive(name.value, type(0)) {
        constructor(name.child("NonNeg").value, signedConstructor)
        constructor(name.child("NegSucc").value, signedConstructor)
    })
}

internal fun kernelWithInt(): LymKernel = kernelWithNat().apply {
    installTestIntegerFamily()
    registerIntPrimitives()
}

internal fun LymKernel.installTestBooleanFamily() {
    checkInductive(lccInductive(CorePrelude.BOOL.value, type(0)) {
        constructor(CorePrelude.TRUE.value, CorePrelude.boolType())
        constructor(CorePrelude.FALSE.value, CorePrelude.boolType())
    })
}

internal fun LymKernel.installTestFalse() {
    checkInductive(lccInductive(CorePrelude.FALSE_PROP.value, prop()) {})
}

internal fun LymKernel.installTestEqualityFamily() {
    val equality = CorePrelude.EQ
    val universe = universeParam(0)
    checkInductive(lccInductive(equality.value, lccTerm {
        pi("carrier", sort(universe)) { pi("left", "carrier".v) { "carrier".v to prop } }
    }, universeParameters = listOf(0), parameterCount = 1) {
        constructor(CorePrelude.EQ_REFL.value, pi("carrier", sort(universe)) {
            pi("value", "carrier".v) { const(equality, universe)("carrier".v, "value".v, "value".v) }
        })
    })
}

internal fun kernelWithTestData(): LymKernel = kernelWithNat().apply {
    installTestBooleanFamily()
    installTestEqualityFamily()
}
