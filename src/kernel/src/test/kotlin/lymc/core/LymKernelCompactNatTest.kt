package lymc.core

import java.math.BigInteger
import kotlin.test.*

class LymKernelCompactNatTest {
    private val context = CoreContext.empty
    private val nat = LymTerm.Const(CorePrelude.NAT)
    private val zero = LymTerm.Const(CorePrelude.ZERO)
    private val one = BigInteger.ONE

    @Test fun aShapeOrSpellingDoesNotInstallNaturalPrimitives() {
        val kernel = LymKernel.create()
        val fake = UncheckedInductive(CorePrelude.NAT, type(0), listOf(
            UncheckedConstructor(CorePrelude.ZERO, nat),
            UncheckedConstructor(CorePrelude.SUCC, LymTerm.Pi("pred", nat, nat)),
        ))
        kernel.checkInductive(fake)
        val numeral = CorePrelude.natLiteral(one)
        assertFailsWith<CoreKernelException> { kernel.infer(context, numeral) }
        val constructor = LymTerm.App(LymTerm.Const(CorePrelude.SUCC), zero)
        assertEquals(constructor, kernel.normalize(context, nat, constructor))
        assertEquals(emptyList(), kernel.environment.primitiveRuleIds)
        val base = kernelWithTestData()
        assertFailsWith<CoreKernelException> { kernel.importFrom(base) }

        val fresh = LymKernel.create()
        fresh.importFrom(base)
        assertEquals(nat, fresh.infer(context, numeral))
        assertTrue(CoreNatPrimitives.RULE_ID in fresh.environment.primitiveRuleIds)
        val real = checkNotNull(base.environment.lookupInductive(CorePrelude.NAT))
        assertFailsWith<CoreKernelException> { fresh.registerNatPrimitives(real, real.constructors[1], real.constructors[0]) }
        assertEquals(numeral, fresh.whnf(context, constructor))
    }

    @Test fun conversionPreservesTheRegisteredTypeAndRejectsDifferentNumerals() {
        val kernel = kernelWithInt()
        assertFailsWith<IllegalArgumentException> { CorePrelude.natLiteral(one.negate()) }
        val counterfeit = object : BigInteger("-1") {
            override fun signum(): Int = 1
            override fun toByte(): Byte = 0
            override fun toShort(): Short = 0
        }
        assertFailsWith<IllegalArgumentException> { CorePrelude.natLiteral(counterfeit) }
        val large = one.shiftLeft(512)
        val value = CorePrelude.natLiteral(large)
        val next = CorePrelude.natLiteral(large.add(one))
        val mixed = LymTerm.App(LymTerm.Const(CorePrelude.SUCC), value)
        assertEquals(nat, kernel.infer(context, value))
        assertEquals(CorePrelude.intType(), kernel.infer(context, LymTerm.Literal(CoreLiteral.IntValue(large))))
        assertTrue(kernel.isDefEq(context, nat, zero, CorePrelude.natLiteral(BigInteger.ZERO)))
        assertTrue(kernel.isDefEq(context, nat, mixed, next))
        assertFalse(kernel.isDefEq(context, nat, mixed, value))
        assertFalse(kernel.isDefEq(context, value, LymTerm.Literal(CoreLiteral.IntValue(large))))
        assertEquals(next, kernel.normalize(context, nat, mixed))

        val symbolic = context.extend("n", nat)
        val successor = LymTerm.App(LymTerm.Const(CorePrelude.SUCC), bound(0))
        assertEquals(successor, kernel.whnf(symbolic, successor))
        assertFalse(kernel.isDefEq(symbolic, nat, successor, next))
        val constant = LName("value.at")
        kernel.checkDeclaration(UncheckedDeclaration(constant, nat, value))
        assertTrue(kernel.isDefEq(context, nat, LymTerm.App(LymTerm.Const(CorePrelude.SUCC), LymTerm.Const(constant)), next))
    }

    @Test fun oneCompactConstructorLayerPreservesDeBruijnBindersAndTheDependentMotive() {
        val kernel = kernelWithTestData()
        val naturalNumbers = checkNotNull(kernel.environment.natPrimitives)
        val large = one.shiftLeft(1_024)
        val compact = CorePrelude.natLiteral(large)
        val predecessor = CorePrelude.natLiteral(large.subtract(one))
        val zeroBranch = CorePrelude.natLiteral(BigInteger.ZERO)
        val step = LymTerm.Lam("n", nat, LymTerm.Lam("ih", nat, bound(1)))
        val dataMotive = LymTerm.Lam("n", nat, nat)
        val recursor = LymTerm.Const(naturalNumbers.recursor.recursorName, listOf(CoreLevel.Fixed(1)))
        val expression = recursor.apps(listOf(dataMotive, zeroBranch, step, compact))
        assertEquals(predecessor, kernel.normalize(context, nat, expression))
        assertEquals(zeroBranch, kernel.normalize(context, nat, recursor.apps(listOf(dataMotive, zeroBranch, step, zeroBranch))))

        val level = CoreLevel.Fixed(1)
        fun identity(value: LymTerm) = CorePrelude.eqType(nat, value, value, level)
        fun refl(value: LymTerm) = CorePrelude.eqRefl(nat, value, level)
        val proofMotive = LymTerm.Lam("n", nat, identity(bound(0)))
        val proofStep = LymTerm.Lam("n", nat, LymTerm.Lam("ih", identity(bound(0)), refl(LymTerm.App(LymTerm.Const(CorePrelude.SUCC), bound(1)))))
        val proof = LymTerm.Const(naturalNumbers.recursor.recursorName, listOf(CoreLevel.Fixed(0)))
            .apps(listOf(proofMotive, refl(zero), proofStep, compact))
        kernel.checkTerm(context, proof, identity(compact))
        val reducedProof = kernel.whnf(context, proof)
        assertEquals(CorePrelude.EQ_REFL, reducedProof.headConst())
        kernel.checkTerm(context, reducedProof, identity(compact))

        val family = LName("IndexedNatural")
        kernel.checkInductive(UncheckedInductive(family, LymTerm.Pi("index", nat, type(0)), emptyList()))
        val indexed = LymTerm.Const(family)
        val fromConstructor = indexed.app(LymTerm.App(LymTerm.Const(CorePrelude.SUCC), predecessor))
        val fromLiteral = indexed.app(compact)
        val dependent = context.extend("item", fromConstructor)
        kernel.checkTerm(dependent, bound(0), fromLiteral)
        assertFalse(kernel.isTypeDefEq(context, indexed.app(predecessor), fromLiteral))
    }

    @Test fun compactLiteralDependenciesSurviveCheckedDeltaCapture() {
        val installed = kernelWithTestData()
        val producer = installed.copy()
        val name = LName("native.result")
        producer.checkDeclaration(UncheckedDeclaration(name, nat, CorePrelude.natLiteral(one)))
        val delta = assertNotNull(CheckedEnvironmentDelta.capture(producer.environment, setOf(name)))
        val target = installed.copy()
        val noRegistration = LymEnvironment(target.environment.declarationsByName, target.environment.inductivesByName)
        assertTrue(target.installCheckedDelta(delta))
        assertNull(delta.installIn(noRegistration))
    }
}
