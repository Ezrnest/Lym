package lymc.installation

import java.math.BigInteger
import lymc.core.CoreKernelException
import lymc.core.CorePrelude
import lymc.core.LName
import lymc.core.LymTerm
import lymc.core.UncheckedConstructor
import lymc.core.UncheckedDeclaration
import lymc.core.UncheckedInductive
import lymc.core.UncheckedInductiveBlock
import lymc.core.bound
import lymc.core.lccTerm
import lymc.core.level
import lymc.core.prop
import lymc.core.type
import lymc.core.universeParam
import lymc.sir.SirCase
import lymc.sir.SirFunction
import lymc.sir.SirValue
import kotlin.test.Test
import kotlin.test.assertContains
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertFalse
import kotlin.test.assertIs
import kotlin.test.assertNotEquals
import kotlin.test.assertTrue

class RuntimeVariantTest {
    private val sequence = LName("fixture.Sequence")
    private val empty = sequence.child("empty")
    private val prepend = sequence.child("prepend")
    private val remaining = LName("fixture.remaining")
    private val nat = LymTerm.Const(CorePrelude.NAT)
    private val universe = universeParam(0)
    private val concrete = level(0)
    private val naturalSequence = lccTerm { const(sequence, concrete)(nat) }

    @Test fun openPropositionArgumentsEraseOnlyProofFieldsFromTagOnlyVariants() {
        val predicate = LymTerm.Const(LName("fixture.Fact"))
        val decision = LymTerm.Const(LName("fixture.Tag"))
        val stored = LymTerm.Const(LName("fixture.StoredTag"))
        val witness = decision.name.child("witness")
        val absent = decision.name.child("absent")
        val produce = LName("fixture.produceTag")
        val tagFromProof = LName("fixture.tagFromProof")
        val passStored = LName("fixture.passStored")
        val proposition = LymTerm.App(predicate, bound(0))
        val underProof = LymTerm.App(predicate, bound(1))
        val decisionType = LymTerm.App(decision, underProof)
        val storedType = LymTerm.App(stored, proposition)
        val module = ModuleInstallation().install("fixture") {
            basis()
            inductive(UncheckedInductive(predicate.name, LymTerm.Pi(nat, prop()), emptyList()))
            val family = LymTerm.Pi(prop(), type(0))
            inductive(UncheckedInductive(decision.name, family, listOf(
                UncheckedConstructor(witness, LymTerm.Pi(prop(), LymTerm.Pi(bound(0), LymTerm.App(decision, bound(1))))),
                UncheckedConstructor(absent, LymTerm.Pi(prop(), LymTerm.App(decision, bound(0)))),
            ), parameterCount = 1))
            inductive(UncheckedInductive(stored.name, family, listOf(
                UncheckedConstructor(stored.name.child("hold"),
                    LymTerm.Pi(prop(), LymTerm.Pi(LymTerm.App(decision, bound(0)), LymTerm.App(stored, bound(1))))),
            ), parameterCount = 1))
            val parameter = bound(2)
            val tag = SirValue.Constructor(decision.name, witness, genericArguments = listOf(parameter),
                fields = listOf(SirValue.Proof(bound(0))))
            publish(SirFunction(tagFromProof, emptyList(), listOf(prop(), nat, bound(1)), LymTerm.App(decision, parameter), tag, 0),
                lccTerm { const(witness)(parameter, bound(0)) })
            val call = SirValue.Call(tagFromProof, emptyList(), emptyList(),
                listOf(SirValue.TypeValue(underProof), SirValue.Local(0), SirValue.Proof(bound(0))))
            publish(SirFunction(produce, emptyList(), listOf(nat, proposition), decisionType, call, 0),
                lccTerm { const(tagFromProof)(underProof, bound(1), bound(0)) })
            publish(SirFunction(passStored, emptyList(), listOf(nat, storedType),
                LymTerm.App(stored, underProof), SirValue.Local(1), 0), bound(0))
        }

        val producer = checkNotNull(module.programOf(produce)).prepare().function
        assertEquals(listOf(0), producer.runtimeParameters.map { it.sourceIndex })
        val layout = checkNotNull(assertIs<RuntimeDataType>(producer.resultType).variant)
        assertTrue(layout.specialized)
        assertEquals(listOf(RuntimeVariantConstructor(witness, emptyList()), RuntimeVariantConstructor(absent, emptyList())),
            layout.constructors)
        val call = producer.runtimeCall(assertIs<SirValue.Call>(producer.sir.returned))
        assertEquals(listOf(1), call.target.runtimeParameters.map { it.sourceIndex })
        assertEquals(listOf(SirValue.Local(0)), call.arguments)
        assertEquals(producer.resultType, call.target.resultType)
        val implementation = assertIs<PureRuntimeFunction>(call.target)
        val construction = implementation.construction(assertIs<SirValue.Constructor>(implementation.sir.returned), implementation.valueScope)
        assertEquals(witness, construction.constructor.name)
        assertEquals(emptyList(), construction.constructor.fields)

        val storedIdentity = checkNotNull(module.programOf(passStored)).prepare().function
        assertEquals(listOf(0, 1), storedIdentity.runtimeParameters.map { it.sourceIndex })
        val argument = storedIdentity.runtimeParameters.last()
        assertEquals(argument.type, storedIdentity.resultType)
        val storedLayout = assertIs<RuntimeDataType>(argument.type).variant
        assertEquals(
            RuntimeVariantConstructor(stored.name.child("hold"), listOf(RuntimeVariantField.Stored(0, producer.resultType))),
            checkNotNull(storedLayout).constructors.single(),
        )
    }

    @Test fun regularVariantsResolveSelfAtTheCheckedConstructorAndMatch() {
        val nested = LName("fixture.nested")
        val build = LName("fixture.build")
        val nestedType = lccTerm { const(sequence, concrete)(naturalSequence) }
        val module = ModuleInstallation().install("fixture") {
            basis()
            publishRemaining()
            publish(SirFunction(nested, emptyList(), listOf(nestedType), nestedType, SirValue.Local(0), 0), bound(0))
            publish(SirFunction(build, emptyList(), emptyList(), naturalSequence, construction(), 0), constructed())
        }

        val producer = checkNotNull(module.programOf(build)).prepare().function
        val construction = producer.construction(assertIs<SirValue.Constructor>(producer.sir.returned), producer.valueScope)
        val data = construction.type
        val shape = checkNotNull(data.variant)
        assertFalse(shape.specialized)
        val natType = RuntimeDataType(nat.name)
        assertEquals(listOf(empty, prepend), shape.constructors.map { it.name })
        assertEquals(listOf(RuntimeVariantField.Stored(0, natType, familyParameter = 0), RuntimeVariantField.Self(2)),
            shape.constructors[1].fields)
        assertEquals(listOf(RuntimeField(0, natType), RuntimeField(2, data)), construction.constructor.fields)

        val consumer = checkNotNull(module.programOf(remaining)).prepare()
        val function = consumer.function
        val match = function.match(assertIs<SirValue.Match>(function.sir.returned), function.valueScope)
        assertEquals(data, match.subjectType)
        assertEquals(construction.constructor.fields, match.cases[1].constructor.fields)
        val branch = match.cases[1]
        assertEquals(2, branch.scope.localSlot(3))
        assertEquals(data, function.typeOf(branch.body, branch.scope))
        val emptyTerm = lccTerm { const(empty, concrete)(nat) }
        assertEquals(emptyTerm, consumer.bind(listOf(constructed())).normalizeCall())

        val outer = assertIs<RuntimeDataType>(checkNotNull(module.programOf(nested)).prepare().function.resultType)
        assertNotEquals(data, outer)
        assertEquals(listOf(RuntimeVariantField.Stored(0, data, familyParameter = 0), RuntimeVariantField.Self(2)),
            checkNotNull(outer.variant).constructors[1].fields)
    }

    @Test fun constructorFieldsCannotBeDisguisedAsStaticParameters() {
        val name = LName("fixture.changed")
        val module = ModuleInstallation().install("fixture") {
            basis()
            val forged = construction().let {
                SirValue.Constructor(it.family, it.name, it.universes, it.genericArguments + natural(7), it.fields.drop(1))
            }
            publish(SirFunction(name, emptyList(), emptyList(), naturalSequence, forged, 0), constructed())
        }
        val entry = checkNotNull(module.programOf(name)).prepare()
        assertContains(assertFailsWith<CoreKernelException> { entry.function }.message.orEmpty(),
            "changes the checked boundary between type arguments and fields")
    }

    @Test fun anExistentialFieldCannotSelectTheElementTypeOfANestedVariant() {
        val name = LName("fixture.Package")
        val packed = lccTerm { const(name)(natural(0)) }
        val module = ModuleInstallation().install("fixture") {
            basis()
            val pack = lccTerm {
                pi("T", type(0)) { pi("xs", const(sequence, concrete)("T".v)) { packed } }
            }
            inductive(UncheckedInductive(name, LymTerm.Pi(nat, type(1)),
                listOf(UncheckedConstructor(name.child("pack"), pack)), parameterCount = 0))
            publish(SirFunction(remaining, emptyList(), listOf(packed), packed, SirValue.Local(0), 0), bound(0))
        }
        val entry = checkNotNull(module.programOf(remaining)).prepare()
        assertContains(assertFailsWith<CoreKernelException> { entry.function }.message.orEmpty(), "has no supported runtime data type")
    }

    @Test fun higherOrderRecursionRequiresAnotherRuntimeLayout() {
        val name = LName("fixture.Delay")
        val delayed = lccTerm { const(name, concrete)(nat) }
        val module = ModuleInstallation().install("fixture") {
            basis()
            val sort = LymTerm.Pi(type(universe), type(universe))
            val later = lccTerm { pi("A", type(universe)) {
                pi("observe", pi("n", nat) { const(name, universe)("A".v) }) { const(name, universe)("A".v) }
            } }
            inductive(UncheckedInductive(name, sort, listOf(UncheckedConstructor(name.child("later"), later)),
                parameterCount = 1, universeParameters = listOf(0)))
            publish(SirFunction(remaining, emptyList(), listOf(delayed), delayed, SirValue.Local(0), 0), bound(0))
        }
        val entry = checkNotNull(module.programOf(remaining)).prepare()
        assertContains(assertFailsWith<CoreKernelException> { entry.function }.message.orEmpty(), "has no supported runtime data type")
    }

    @Test fun aHigherOrderRecursiveFieldInTheOtherFamilyCannotBecomeADirectRuntimeEdge() {
        val value = LymTerm.Const(LName("fixture.Value"))
        val thunk = LymTerm.Const(LName("fixture.Thunk"))
        val module = ModuleInstallation().install("fixture") {
            basis()
            val block = UncheckedInductiveBlock(listOf(
                UncheckedInductive(value.name, type(0), listOf(
                    UncheckedConstructor(value.name.child("empty"), value),
                    UncheckedConstructor(value.name.child("delay"), LymTerm.Pi(thunk, value)),
                )),
                UncheckedInductive(thunk.name, type(0), listOf(
                    UncheckedConstructor(thunk.name.child("later"), LymTerm.Pi(LymTerm.Pi(nat, value), thunk)),
                )),
            ))
            inductives(block, setOf(value.name, thunk.name), emptySet(), emptyMap())
            publish(SirFunction(remaining, emptyList(), listOf(value), value, SirValue.Local(0), 0), bound(0))
        }
        val entry = checkNotNull(module.programOf(remaining)).prepare()
        assertContains(assertFailsWith<CoreKernelException> { entry.function }.message.orEmpty(), "has no supported runtime data type")
    }

    private fun InstallationTransaction.basis() {
        inductive(UncheckedInductive(nat.name, type(0), listOf(
            UncheckedConstructor(nat.name.child("Zero"), nat),
            UncheckedConstructor(nat.name.child("Succ"), LymTerm.Pi(nat, nat)),
        )))
        bindNaturalLiterals()
        val emptyType = lccTerm { pi("A", type(universe)) { const(sequence, universe)("A".v) } }
        val prependType = lccTerm { pi("A", type(universe)) {
            pi("head", "A".v) { pi("stamp", nat) { pi("tail", const(sequence, universe)("A".v)) {
                const(sequence, universe)("A".v)
            } } }
        } }
        inductive(UncheckedInductive(sequence, LymTerm.Pi(type(universe), type(universe)),
            listOf(UncheckedConstructor(empty, emptyType), UncheckedConstructor(prepend, prependType)),
            parameterCount = 1, universeParameters = listOf(0)), ghostParameters = mapOf(prepend to setOf(2)))
    }

    private fun InstallationTransaction.publishRemaining() {
        val recursor = checkNotNull(environment.lookupInductive(sequence)).recursor
        val levels = recursor.universeParameters.map { if (it == 0) concrete else level(1) }
        val motive = LymTerm.Lam(naturalSequence, naturalSequence)
        val emptyCase = SirValue.Constructor(sequence, empty, listOf(concrete), listOf(nat))
        val binders = listOf(nat, nat, naturalSequence, naturalSequence)
        val returned = SirValue.Match(sequence, levels, listOf(nat), emptyList(), motive, SirValue.Local(0),
            listOf(SirCase(empty, emptyList(), emptyCase), SirCase(prepend, binders, SirValue.Local(3))))
        val term = lccTerm { const(recursor.recursorName, *levels.toTypedArray())(
            nat, motive, const(empty, concrete)(nat), binders.foldRight(bound(1), LymTerm::Lam), bound(0),
        ) }
        publish(SirFunction(remaining, emptyList(), listOf(naturalSequence), naturalSequence, returned, 0), term)
    }

    private fun construction(): SirValue.Constructor =
        SirValue.Constructor(sequence, prepend, listOf(concrete), listOf(nat), listOf(
            SirValue.Natural(BigInteger.valueOf(7)), SirValue.Ghost(natural(9)),
            SirValue.Constructor(sequence, empty, listOf(concrete), listOf(nat)),
        ))

    private fun constructed(): LymTerm = lccTerm {
        const(prepend, concrete)(nat, natural(7), natural(9), const(empty, concrete)(nat))
    }

    private fun natural(value: Long) = CorePrelude.natLiteral(BigInteger.valueOf(value))

    private fun InstallationTransaction.publish(sir: SirFunction, term: LymTerm) =
        program(sir, UncheckedDeclaration(sir.name, sir.parameterTypes.foldRight(sir.returnType, LymTerm::Pi),
            sir.parameterTypes.foldRight(term, LymTerm::Lam)))
}
