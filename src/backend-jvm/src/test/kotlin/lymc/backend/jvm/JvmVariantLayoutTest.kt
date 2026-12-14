package lymc.backend.jvm

import java.math.BigInteger
import java.nio.file.Path
import lymc.backend.jvm.application.defaultJvmTarget
import lymc.backend.jvm.ir.JvmDataLayout
import lymc.backend.jvm.ir.JvmProgram
import lymc.backend.jvm.ir.JvmStaticMethod
import lymc.backend.jvm.ir.JvmTargetConfig
import lymc.backend.jvm.ir.JvmValue
import lymc.backend.jvm.ir.JvmValueType
import lymc.backend.jvm.ir.JvmVariantConstructor
import lymc.backend.jvm.ir.JvmVariantField
import lymc.backend.jvm.ir.canonicalValueLayout
import lymc.backend.jvm.ir.JvmCommandResult
import lymc.backend.jvm.ir.JvmCommandScalar
import lymc.backend.jvm.lowering.lowerJvmCommandResult
import lymc.backend.jvm.validation.CheckedJvmReturn
import lymc.backend.jvm.validation.checkJvmResultEncoding
import lymc.core.CorePrelude
import lymc.core.LName
import lymc.core.LymTerm
import lymc.core.UncheckedConstructor
import lymc.core.UncheckedDeclaration
import lymc.core.UncheckedInductive
import lymc.core.bound
import lymc.core.lccTerm
import lymc.core.level
import lymc.core.type
import lymc.core.universeParam
import lymc.erasure.lowerToMir
import lymc.installation.ModuleInstallation
import lymc.installation.InstallationTransaction
import lymc.launcher.JVM_ENTRY_CLASS
import lymc.mir.MirDataType
import lymc.mir.MirVariant
import lymc.mir.MirVariantConstructor
import lymc.mir.MirVariantField
import lymc.mir.VariantCases
import lymc.sir.SirCase
import lymc.sir.SirFunction
import lymc.sir.SirValue
import lymc.translation.validation.CheckedMir
import org.junit.jupiter.api.io.TempDir
import kotlin.test.Test
import kotlin.test.assertContains
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertIs

class JvmVariantLayoutTest {
    @TempDir lateinit var directory: Path

    @Test fun privateRecursiveCarriersKeepTagsAndEqualTypedSlotsDistinct() {
        val input = variantProgram()
        val application = generateJvmFixture(input)
        val verified = assertIs<CheckedJvmReturn>(application.checked)
        val functions = verified.target.functions
        val match = assertIs<JvmValue.VariantMatch>(functions[0].returnExpression)
        val construction = assertIs<JvmValue.ConstructVariant>(functions[1].returnExpression)

        fun checkRejected(index: Int, returned: JvmValue, message: String) {
            val method = functions[index]
            val changed = functions.toMutableList()
            changed[index] = method.withReturnExpression(returned)
            val wellTyped = JvmProgram(changed)
            assertContains(assertFailsWith<IllegalArgumentException> {
                CheckedJvmReturn.verify(input, wellTyped, verified.config)
            }.message.orEmpty(), message)
        }
        checkRejected(1, JvmValue.ConstructVariant(construction.type, 2, construction.fields), "changes a variant constructor tag")
        val (left, right, tail) = construction.fields
        checkRejected(1, JvmValue.ConstructVariant(construction.type, 1, listOf(right, left, tail)), "changes the returned operand")
        val (empty, selected, alternate) = match.cases
        checkRejected(0, JvmValue.VariantMatch(match.type, match.subject, listOf(empty, alternate, selected)), "changes the local operand")

        assertEquals(2, Regex("`lymEntry_lym_1`\\(").findAll(application.source).count()) // declaration and one subject evaluation
        val jar = directory.resolve("variant.jar")
        application.compile().writeJar(jar)
        withJvmFixture(jar) { loaded ->
            assertEquals("9", loaded.display(7, 9))
        }
    }

    @Test fun resultEncodingChecksExactTagsSlotsAndRecursiveFields() {
        val application = generateJvmFixture(variantProgram().rootedAt(1))
        val checked = (application.checked as CheckedJvmReturn)
        val plan = assertIs<JvmCommandResult.Variant>(lowerJvmCommandResult(checked.input, checked.config))
        val (empty, selected, alternate) = plan.cases
        fun checkRejected(emitted: JvmCommandResult.Case, message: String) {
            val candidate = JvmCommandResult.Variant(plan.type, plan.list, listOf(empty, emitted, alternate))
            assertContains(assertFailsWith<IllegalArgumentException> {
                checkJvmResultEncoding(checked, candidate)
            }.message.orEmpty(), message)
        }
        checkRejected(alternate, "changes a constructor tag")
        val (left, right, tail) = selected.fields
        val wrongOrder = JvmCommandResult.Case(selected.constructor, selected.displayName, listOf(right, left, tail))
        checkRejected(wrongOrder, "changes the retained field order")
        val wrongTail = tail.copy(result = JvmCommandResult.Scalar(JvmCommandScalar.NAT))
        val wrongRecursion = JvmCommandResult.Case(selected.constructor, selected.displayName, listOf(left, right, wrongTail))
        checkRejected(wrongRecursion, "changes a recursive field")

        val jar = directory.resolve("result.jar")
        application.compile().writeJar(jar)
        withJvmFixture(jar) { loaded ->
            assertEquals("Sequence.first(7, 9, Sequence.empty)", loaded.display(7, 9))
        }
    }

    @Test fun changingACompanionEdgeIsDetectedEvenWhenTheSelectedConstructorIsUnchanged() {
        val left = "test.Left"
        val right = "test.Right"
        val selected = listOf(MirVariantConstructor("$left.step", listOf(MirVariantField.Peer(right))))
        val peer = listOf(MirVariantConstructor("$right.back", listOf(MirVariantField.Peer(left))))
        val type = MirDataType(left, MirVariant(VariantCases(selected, mapOf(right to peer))))
        assertEquals(type, type.peer(right).peer(left))
        assertFailsWith<IllegalArgumentException> { MirDataType(left, MirVariant(selected)) }
        val config = defaultJvmTarget(JvmStaticMethod(JVM_ENTRY_CLASS, "lymEntry"))
        val actual = assertIs<JvmDataLayout.Variant>(config.canonicalValueLayout(type))
        val wrongField = JvmVariantConstructor("$right.back", listOf(JvmVariantField.Self))
        val wrong = JvmValueType.Variant(left, VariantCases(actual.type.constructors, mapOf(right to listOf(wrongField))))
        val changed = JvmTargetConfig(config.method, config.layouts + (type to JvmDataLayout.Variant(wrong)))
        assertContains(assertFailsWith<IllegalArgumentException> {
            changed.canonicalValueLayout(type)
        }.message.orEmpty(), "changes a constructor or field")

        val plan = assertIs<JvmCommandResult.Variant>(lowerJvmCommandResult(type, config))
        checkJvmResultEncoding(type, config, plan)
        val remote = plan.block.companions.getValue(right).single()
        val reentered = JvmCommandResult.Case(remote.constructor, remote.displayName,
            listOf(JvmCommandResult.Field(0, JvmCommandResult.Self)))
        val forged = plan.copy(block = VariantCases(plan.cases, mapOf(right to listOf(reentered))))
        assertContains(assertFailsWith<IllegalArgumentException> {
            checkJvmResultEncoding(type, config, forged)
        }.message.orEmpty(), "changes a mutual family")
        assertFailsWith<IllegalArgumentException> { checkJvmResultEncoding(type, config, plan.copy(block = VariantCases(plan.cases))) }
    }

    private fun variantProgram(): CheckedMir {
        val family = LName("fixture.Sequence")
        val empty = family.child("empty")
        val first = family.child("first")
        val second = family.child("second")
        val build = LName("fixture.build")
        val entry = LName("fixture.main")
        val nat = LymTerm.Const(CorePrelude.NAT)
        val u = universeParam(0)
        val concrete = level(0)
        val naturalSequence = lccTerm { const(family, concrete)(nat) }

        val module = ModuleInstallation().install("fixture") {
            inductive(UncheckedInductive(nat.name, type(0), listOf(
                UncheckedConstructor(nat.name.child("Zero"), nat),
                UncheckedConstructor(nat.name.child("Succ"), LymTerm.Pi(nat, nat)),
            )))
            bindNaturalLiterals()
            val emptyType = lccTerm { pi("A", type(u)) { const(family, u)("A".v) } }
            val nonemptyType = lccTerm { pi("A", type(u)) {
                pi("left", "A".v) { pi("right", "A".v) {
                    pi("tail", const(family, u)("A".v)) { const(family, u)("A".v) }
                } }
            } }
            inductive(UncheckedInductive(family, LymTerm.Pi(type(u), type(u)), listOf(
                UncheckedConstructor(empty, emptyType),
                UncheckedConstructor(first, nonemptyType),
                UncheckedConstructor(second, nonemptyType),
            ), parameterCount = 1, universeParameters = listOf(0)))

            val nil = SirValue.Constructor(family, empty, listOf(concrete), listOf(nat))
            val pair = SirValue.Constructor(family, first, listOf(concrete), listOf(nat), listOf(SirValue.Local(0), SirValue.Local(1), nil))
            publish(SirFunction(build, emptyList(), listOf(nat, nat), naturalSequence, pair, 0), lccTerm {
                const(first, concrete)(nat, bound(1), bound(0), const(empty, concrete)(nat))
            })

            val recursor = checkNotNull(environment.lookupInductive(family)).recursor
            val levels = recursor.universeParameters.map { if (it == 0) concrete else level(1) }
            val motive = LymTerm.Lam(naturalSequence, nat)
            val number = BigInteger.ZERO
            val binders = listOf(nat, nat, naturalSequence, nat)
            val returned = SirValue.Match(family, levels, listOf(nat), emptyList(), motive,
                SirValue.Call(build, emptyList(), emptyList(), listOf(SirValue.Local(0), SirValue.Local(1))), listOf(
                    SirCase(empty, emptyList(), SirValue.Natural(number)),
                    SirCase(first, binders, SirValue.Local(3)),
                    SirCase(second, binders, SirValue.Local(2)),
                ))
            publish(SirFunction(entry, emptyList(), listOf(nat, nat), nat, returned, 0), lccTerm {
                const(recursor.recursorName, *levels.toTypedArray())(
                    nat, motive, CorePrelude.natLiteral(number),
                    binders.foldRight(bound(2), LymTerm::Lam), binders.foldRight(bound(3), LymTerm::Lam),
                    const(build)(bound(1), bound(0)),
                )
            })
        }
        val prepared = checkNotNull(module.programOf(entry)).prepare()
        return CheckedMir.verifyErasure(prepared, lowerToMir(prepared))
    }

    private fun InstallationTransaction.publish(sir: SirFunction, term: LymTerm) =
        program(sir, UncheckedDeclaration(sir.name, sir.parameterTypes.foldRight(sir.returnType, LymTerm::Pi),
            sir.parameterTypes.foldRight(term, LymTerm::Lam)))
}
