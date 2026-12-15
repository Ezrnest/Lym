package lymc.installation

import java.math.BigInteger
import lymc.core.CoreInterfaceEntry
import lymc.core.CoreKernelException
import lymc.core.CoreLevel
import lymc.core.CorePrelude
import lymc.core.LName
import lymc.core.LymKernel
import lymc.core.LymTerm
import lymc.core.UncheckedConstructor
import lymc.core.UncheckedDeclaration
import lymc.core.UncheckedInductive
import lymc.core.UncheckedInductiveBlock
import lymc.core.UncheckedRecordClass
import lymc.core.bound
import lymc.core.lccInductive
import lymc.core.level
import lymc.core.prop
import lymc.core.type
import lymc.signature.CallRequirement
import lymc.sir.SirCase
import lymc.sir.SirFunction
import lymc.sir.SirValue
import kotlin.test.Test
import kotlin.test.assertContains
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertSame

class ProgramInstallationTest {
    @Test fun functionReferenceRequiresTheCheckedHeadDomainsAndArgumentOrder() {
        val tag = LymTerm.Const(LName("ops.Tag"))
        val first = LName("ops.first")
        val second = LName("ops.second")
        val signature = LymTerm.Pi(tag, LymTerm.Pi(tag, tag))
        val store = ModuleInstallation()
        val provider = store.install("ops") {
            inductive(UncheckedInductive(tag.name, type(0), listOf(UncheckedConstructor(tag.name.child("one"), tag))))
            for ((slot, function) in listOf(first, second).withIndex()) {
                program(SirFunction(function, emptyList(), listOf(tag, tag), tag, SirValue.Local(slot), 0),
                    UncheckedDeclaration(function, signature, LymTerm.Lam(tag, LymTerm.Lam(tag, bound(1 - slot)))))
            }
        }
        fun install(owner: String, target: LName = first, order: List<Int> = listOf(0, 1),
                    domains: List<LymTerm> = listOf(tag, tag)) = store.install(owner, listOf(provider)) {
            val name = LName("$owner.op")
            val closure = SirValue.Lambda(domains, SirValue.Call(target, emptyList(), emptyList(), order.map { SirValue.Local(it) }))
            program(SirFunction(name, emptyList(), emptyList(), signature, closure, 0, isValue = true),
                UncheckedDeclaration(name, signature, LymTerm.Const(first)))
        }
        assertNotNull(install("original").programOf(LName("original.op"))).prepare()
        assertFailsWith<CoreKernelException> { install("changed", second) }
        assertFailsWith<CoreKernelException> { install("reversed", order = listOf(1, 0)) }
        assertFailsWith<CoreKernelException> { install("missing", order = listOf(0)) }
        assertFailsWith<CoreKernelException> { install("wrong", domains = listOf(tag, type(0))) }
    }

    @Test fun constructorReferenceChecksTheOriginalFamilyConstructorAndFieldOrder() {
        val tag = LymTerm.Const(LName("ops.Tag"))
        val edge = LymTerm.Const(LName("ops.Edge"))
        val first = edge.name.child("left")
        val second = edge.name.child("right")
        val signature = LymTerm.Pi(tag, LymTerm.Pi(tag, edge))
        val store = ModuleInstallation()
        val provider = store.install("ops") {
            inductive(UncheckedInductive(tag.name, type(0), listOf(UncheckedConstructor(tag.name.child("one"), tag))))
            inductive(UncheckedInductive(edge.name, type(0), listOf(
                UncheckedConstructor(first, signature), UncheckedConstructor(second, signature))))
        }
        fun install(owner: String, family: LName = edge.name, constructor: LName = first,
                    order: List<Int> = listOf(0, 1)) = store.install(owner, listOf(provider)) {
            val name = LName("$owner.op")
            val body = SirValue.Constructor(family, constructor, fields = order.map { SirValue.Local(it) })
            val closure = SirValue.Lambda(listOf(tag, tag), body)
            program(SirFunction(name, emptyList(), emptyList(), signature, closure, 0, isValue = true),
                UncheckedDeclaration(name, signature, LymTerm.Const(first)))
        }
        assertNotNull(install("original").programOf(LName("original.op"))).prepare()
        assertFailsWith<CoreKernelException> { install("family", family = tag.name) }
        assertFailsWith<CoreKernelException> { install("other", constructor = second) }
        assertFailsWith<CoreKernelException> { install("reversed", order = listOf(1, 0)) }
        assertFailsWith<CoreKernelException> { install("missing", order = listOf(0)) }
    }

    @Test fun anImportedPureCallCarriesItsErasedSignatureWithoutAProgramBody() {
        val tag = LymTerm.Const(LName("library.Tag"))
        val target = LName("library.keep")
        val condition = LymTerm.Pi(prop(), LymTerm.Pi(bound(0), bound(1)))
        val evidence = LymTerm.Lam(prop(), LymTerm.Lam(bound(0), bound(0)))
        val stamp = LymTerm.Const(tag.name.child("mark"))
        val supplier = ModuleInstallation().install("library") {
            inductive(UncheckedInductive(tag.name, type(0), listOf(UncheckedConstructor(stamp.name, tag))))
            program(SirFunction(target, emptyList(), listOf(tag, tag, condition), tag, SirValue.Local(1), 0,
                requirements = listOf(CallRequirement("evidence", isStatic = true)), ghostParameters = listOf(0)),
                UncheckedDeclaration(target, LymTerm.Pi(tag, LymTerm.Pi(tag, LymTerm.Pi(condition, tag))),
                    LymTerm.Lam(tag, LymTerm.Lam(tag, LymTerm.Lam(condition, bound(1))))))
        }
        val store = ModuleInstallation()
        val library = store.installInterface("library", emptyList(), emptySet(), supplier.exports, supplier.publicationInterface())
        assertNull(library.programOf(target))

        val operand = SirValue.Local(0)
        fun call(ghost: LymTerm) = SirValue.Call(target, emptyList(), emptyList(), listOf(SirValue.Ghost(ghost), operand, SirValue.Proof(evidence)))
        fun install(module: String, returned: SirValue.Call): CheckedModule = store.install(module, listOf(library)) {
            val entry = LName("$module.entry")
            val body = listOf(stamp, bound(0), evidence).fold(LymTerm.Const(target) as LymTerm, LymTerm::App)
            program(SirFunction(entry, emptyList(), listOf(tag), tag, returned, 0),
                UncheckedDeclaration(entry, LymTerm.Pi(tag, tag), LymTerm.Lam(tag, body)))
        }
        val checked = call(stamp)
        val client = install("client", checked)
        val runtimeCall = assertNotNull(client.programOf(LName("client.entry"))).prepare().function.runtimeCall(checked)
        val imported = assertIs<ImportedPureRuntimeFunction>(runtimeCall.target)
        assertEquals(target, imported.name)
        val parameter = imported.runtimeParameters.single()
        assertEquals(1, parameter.sourceIndex)
        assertEquals(tag.name, assertIs<RuntimeDataType>(parameter.type).name)
        assertEquals(parameter.type, imported.resultType)
        assertEquals(listOf(operand), runtimeCall.arguments)
        assertContains(assertFailsWith<CoreKernelException> { install("forged", call(bound(0))) }.message.orEmpty(), "changes ghost operand 1")
    }

    @Test fun oneGenericLibraryEntrySuppliesConcreteAndGenericThinCallers() {
        val tag = LymTerm.Const(LName("library.Tag"))
        val stamp = LymTerm.Const(tag.name.child("mark"))
        val keep = LName("library.keep")
        val data = type(0)
        val parameterType = RuntimeTypeParameter(1)
        val supplier = ModuleInstallation().install("library") {
            inductive(UncheckedInductive(tag.name, data, listOf(UncheckedConstructor(stamp.name, tag))))
            program(SirFunction(keep, emptyList(), listOf(data, data, tag, bound(1)), bound(2), SirValue.Local(3), 2),
                UncheckedDeclaration(keep, LymTerm.Pi(data, LymTerm.Pi(data, LymTerm.Pi(tag, LymTerm.Pi(bound(1), bound(2))))),
                    LymTerm.Lam(data, LymTerm.Lam(data, LymTerm.Lam(tag, LymTerm.Lam(bound(1), bound(0)))))))
        }
        val provided = assertIs<CheckedExecutable.Pure>(supplier.libraryExecutablesOf(listOf(keep)).getValue(keep)).libraryFunction
        assertEquals(listOf(2, 3), provided.runtimeParameters.map(RuntimeParameter::sourceIndex))
        val concrete = assertIs<RuntimeDataType>(provided.runtimeParameters[0].type)
        assertEquals(tag.name, concrete.name)
        assertEquals(parameterType, provided.runtimeParameters[1].type)
        assertEquals(parameterType, provided.resultType)

        val store = ModuleInstallation()
        val thin = store.installInterface("library", emptyList(), emptySet(), supplier.exports, supplier.publicationInterface())
        assertNull(thin.programOf(keep))
        val literal = SirValue.Constructor(tag.name, stamp.name)
        val closed = SirValue.Call(keep, emptyList(), listOf(tag, tag), listOf(literal, SirValue.Local(0)))
        val open = SirValue.Call(keep, emptyList(), listOf(tag, bound(1)), listOf(literal, SirValue.Local(1)))
        val concreteName = LName("client.concrete")
        val forwardName = LName("client.forward")
        fun apply(typeArgument: LymTerm): LymTerm = listOf(tag, typeArgument, stamp, bound(0))
            .fold(LymTerm.Const(keep) as LymTerm, LymTerm::App)
        val client = store.install("client", listOf(thin)) {
            program(SirFunction(concreteName, emptyList(), listOf(tag), tag, closed, 0),
                UncheckedDeclaration(concreteName, LymTerm.Pi(tag, tag), LymTerm.Lam(tag, apply(tag))))
            program(SirFunction(forwardName, emptyList(), listOf(data, bound(0)), bound(1), open, 1),
                UncheckedDeclaration(forwardName, LymTerm.Pi(data, LymTerm.Pi(bound(0), bound(1))),
                    LymTerm.Lam(data, LymTerm.Lam(bound(0), apply(bound(1))))))
        }

        val concreteCall = assertNotNull(client.programOf(concreteName)).prepare().function.runtimeCall(closed)
        val forward = assertIs<CheckedExecutable.Pure>(client.libraryExecutablesOf(listOf(forwardName)).getValue(forwardName)).libraryFunction
        val forwardedCall = forward.runtimeCall(open)
        assertEquals(assertIs<ImportedPureRuntimeFunction>(concreteCall.target), assertIs<ImportedPureRuntimeFunction>(forwardedCall.target))
        for ((call, actual) in listOf(concreteCall to concrete, forwardedCall to RuntimeTypeParameter(0))) {
            assertEquals(provided.runtimeParameters, call.target.runtimeParameters)
            assertEquals(provided.resultType, call.target.resultType)
            assertEquals(mapOf(1 to actual), call.typeArguments)
            assertEquals(listOf(concrete, actual), call.parameterTypes)
            assertEquals(actual, call.resultType)
        }
        assertEquals(closed.arguments, concreteCall.arguments)
        assertEquals(open.arguments, forwardedCall.arguments)
    }

    @Test fun aGhostOperandCannotEraseAnOrdinaryField() {
        val atom = LymTerm.Const(LName("m.Atom"))
        val unit = atom.name.child("one")
        val record = LymTerm.Const(LName("m.Stamped"))
        val intro = record.name.child("intro")
        val entry = LName("m.entry")
        val term = LymTerm.Const(unit)
        val definition = UncheckedDeclaration(entry, record, LymTerm.App(LymTerm.App(LymTerm.Const(intro), term), term))
        val forged = SirValue.Constructor(record.name, intro, fields = listOf(SirValue.Ghost(term), SirValue.Ghost(term)))
        val error = assertFailsWith<CoreKernelException> {
            ModuleInstallation().install("m") {
                inductive(UncheckedInductive(atom.name, type(0), listOf(UncheckedConstructor(unit, atom))))
                inductive(UncheckedRecordClass(record.name, type(0),
                    listOf(UncheckedConstructor(intro, LymTerm.Pi(atom, LymTerm.Pi(atom, record)))), listOf("stamp", "value")),
                    ghostParameters = mapOf(intro to setOf(0)))
                program(SirFunction(entry, emptyList(), emptyList(), record, forged, 0), definition)
            }
        }
        assertContains(error.message.orEmpty(), "ghost operand requires a checked ghost position")
    }

    @Test fun thinInterfacesCheckAndFreezeConstructorGhostPositions() {
        val tag = LymTerm.Const(LName("m.Tag"))
        val step = tag.name.child("step")
        val supplier = ModuleInstallation().install("m") {
            inductive(UncheckedInductive(tag.name, type(0), listOf(
                UncheckedConstructor(tag.name.child("base"), tag),
                UncheckedConstructor(step, LymTerm.Pi(tag, tag)),
            )), ghostParameters = mapOf(step to setOf(0)))
        }
        val surface = supplier.publicationInterface()
        val store = ModuleInstallation()
        fun install(constructor: LName, positions: Set<Int>): CheckedModule {
            val candidate = PublishedModuleInterface(surface.core, surface.effects, surface.signatures, surface.accessors,
                mapOf(constructor to positions))
            return store.installInterface("m", emptyList(), emptySet(), supplier.exports, candidate)
        }
        val positions = surface.ghostParameters.getValue(step).toMutableSet()
        val thin = install(step, positions)
        positions.clear()
        store.install("client", listOf(thin)) { assertEquals(setOf(0), queryGhostParameters(step)) }
        assertContains(assertFailsWith<CoreKernelException> { install(step, setOf(1)) }.message.orEmpty(),
            "ghost field position outside the checked constructor")
        assertContains(assertFailsWith<CoreKernelException> { install(tag.name, setOf(0)) }.message.orEmpty(),
            "ghost fields of unknown constructor")
        assertSame(thin, store.lookup("m"))
    }

    @Test fun ghostLocalsMustMatchCoreAndStayOutOfRuntimeOperands() {
        val tag = LymTerm.Const(LName("m.Tag"))
        val entry = LName("m.keep")
        fun install(initializer: LymTerm, result: SirValue, actualResult: LymTerm) = ModuleInstallation().install("m") {
            inductive(UncheckedInductive(tag.name, type(0), listOf(UncheckedConstructor(tag.name.child("mark"), tag))))
            val value = SirValue.Let(tag, SirValue.Ghost(initializer), result)
            val signature = LymTerm.Pi(tag, LymTerm.Pi(tag, tag))
            val body = LymTerm.Lam(tag, LymTerm.Lam(tag, LymTerm.Let(tag, bound(1), actualResult)))
            program(SirFunction(entry, emptyList(), listOf(tag, tag), tag, value, 0), UncheckedDeclaration(entry, signature, body))
        }
        assertContains(assertFailsWith<CoreKernelException> {
            install(bound(0), SirValue.Local(1), bound(1))
        }.message.orEmpty(), "changes a SIR ghost initializer")
        assertContains(assertFailsWith<CoreKernelException> {
            install(bound(1), SirValue.Local(2), bound(0))
        }.message.orEmpty(), "ghost binding cannot be used as a runtime value")
    }

    @Test fun runtimeLayoutsUseThePinnedImplementation() {
        val store = ModuleInstallation()
        val tag = LymTerm.Const(LName("m.Tag"))
        val mark = tag.name.child("mark")
        val alias = LymTerm.Const(LName("m.Value"))
        val identity = LName("m.keep")
        val installed = store.install("m") {
            inductive(UncheckedInductive(tag.name, type(0), listOf(UncheckedConstructor(mark, tag))))
            define(UncheckedDeclaration(alias.name, type(0), tag))
            program(
                SirFunction(identity, emptyList(), listOf(alias), alias, SirValue.Local(0), 0),
                UncheckedDeclaration(identity, LymTerm.Pi(alias, alias), LymTerm.Lam(alias, bound(0))),
            )
        }
        val entry = assertNotNull(installed.programOf(identity)).prepare()
        val parameter = entry.function.runtimeParameters.single()
        val layout = assertIs<RuntimeDataType>(parameter.type)
        assertEquals(0, parameter.sourceIndex)
        assertEquals(tag.name, layout.name)
        assertEquals(listOf(mark), assertNotNull(layout.variant).constructors.map { it.name })
        assertEquals(layout, entry.function.resultType)

        // Host arguments and source clients must establish the published logical type.
        val input = LymTerm.Const(mark)
        assertFailsWith<CoreKernelException> { entry.bind(listOf(input)) }
        val error = assertFailsWith<CoreKernelException> {
            store.install("client", listOf(installed)) {
                define(UncheckedDeclaration(LName("client.answer"), alias, input))
            }
        }
        assertContains(error.message.orEmpty(), "type mismatch")
    }

    @Test fun aRuntimeParameterCannotBePublishedAsPreconditionEvidence() {
        val function = LName("m.keep")
        val tag = LymTerm.Const(LName("m.Tag"))
        val candidate = SirFunction(function, emptyList(), listOf(tag), tag, SirValue.Local(0), 0,
            requirements = listOf(CallRequirement("evidence", isStatic = true)))
        val definition = UncheckedDeclaration(function, LymTerm.Pi(tag, tag), LymTerm.Lam(tag, bound(0)))

        val failure = assertFailsWith<CoreKernelException> {
            ModuleInstallation().install("m") {
                inductive(UncheckedInductive(tag.name, type(0), listOf(UncheckedConstructor(tag.name.child("mark"), tag))))
                program(candidate, definition)
            }
        }
        assertContains(failure.message.orEmpty(), "precondition parameter 1 must be a proposition")
    }

    @Test fun explicitEliminationCorrespondenceKeepsTheActualDataOperands() {
        val name = LName("m.choose")
        val tag = LymTerm.Const(LName("m.Tag"))
        val levels = listOf(level(1))
        val motive = LymTerm.Lam(tag, LymTerm.Pi(tag, tag))
        fun install(applied: SirValue, argument: LymTerm = bound(0)) = ModuleInstallation().install("m") {
            inductive(UncheckedInductive(tag.name, type(0), listOf(UncheckedConstructor(tag.name.child("mark"), tag))))
            val recursor = checkNotNull(environment.lookupInductive(tag.name)).recursor
            val body = listOf(motive, LymTerm.Lam(tag, bound(0)), bound(1), argument)
                .fold(LymTerm.Const(recursor.recursorName, levels) as LymTerm, LymTerm::App)
            val returned = SirValue.RecursorCall(recursor.recursorName, levels, listOf(
                SirValue.TypeValue(motive), SirValue.Lambda(listOf(tag), SirValue.Local(2)), SirValue.Local(0), applied,
            ))
            val sir = SirFunction(name, emptyList(), listOf(tag, tag), tag, returned, 0)
            program(sir, UncheckedDeclaration(name, LymTerm.Pi(tag, LymTerm.Pi(tag, tag)), LymTerm.Lam(tag, LymTerm.Lam(tag, body))))
        }
        assertNotNull(install(SirValue.Local(1)).programOf(name))
        assertContains(assertFailsWith<CoreKernelException> {
            install(SirValue.Local(1), bound(1))
        }.message.orEmpty(), "does not use the SIR return operand")
        assertContains(assertFailsWith<CoreKernelException> {
            install(SirValue.TypeValue(bound(0)))
        }.message.orEmpty(), "SIR type operand must produce a type")
    }

    private val name = LName("m.keep")
    private val claim = name.child("\$ensures")
    private val universe = CoreLevel.Param(4)
    private val domains = listOf(type(universe), bound(0), bound(1))
    private val resultType = bound(2)
    private val condition = LymTerm.Pi(prop(), LymTerm.Pi(bound(0), bound(1)))
    private val proof = LymTerm.Lam(prop(), LymTerm.Lam(bound(0), bound(0)))
    private val sir = keep(condition)

    @Test fun structuralReentryCannotReplaceAnOriginalParameterCapturedByTheRecursor() {
        val function = LName("m.captured")
        val nat = LymTerm.Const(CorePrelude.NAT)
        val zero = nat.name.child("Zero")
        val next = nat.name.child("Succ")
        val levels = listOf(level(1))
        val tail = LymTerm.Pi(nat, nat)
        val motive = LymTerm.Lam(nat, tail)
        val zeroValue = CorePrelude.natLiteral(BigInteger.ZERO)
        val match = SirValue.Match(nat.name, levels, emptyList(), emptyList(), motive, SirValue.Local(0), listOf(
            SirCase(zero, emptyList(), SirValue.Lambda(listOf(nat), SirValue.Local(1))),
            SirCase(next, listOf(nat, tail), SirValue.Lambda(listOf(nat),
                SirValue.RecursiveCall(0, 2, listOf(SirValue.Natural(BigInteger.ZERO))))),
        ), structuralReturn = true)
        val installed = ModuleInstallation().install("m") {
            inductive(UncheckedInductive(nat.name, type(0), listOf(
                UncheckedConstructor(zero, nat), UncheckedConstructor(next, tail),
            )))
            bindNaturalLiterals()
            val recursor = checkNotNull(environment.lookupInductive(nat.name)).recursor
            val successor = LymTerm.Lam(nat, LymTerm.Lam(tail, LymTerm.Lam(nat, LymTerm.App(bound(1), zeroValue))))
            val body = listOf(motive, LymTerm.Lam(nat, bound(1)), successor, bound(1), bound(0))
                .fold(LymTerm.Const(recursor.recursorName, levels) as LymTerm, LymTerm::App)
            val value = SirValue.Apply(match, listOf(SirValue.Local(1)))
            val candidate = SirFunction(function, emptyList(), listOf(nat, nat), nat, value, 0)
            program(candidate, UncheckedDeclaration(function, LymTerm.Pi(nat, tail), LymTerm.Lam(nat, LymTerm.Lam(nat, body))))
        }
        val entry = checkNotNull(installed.programOf(function)).prepare()
        val carried = CorePrelude.natLiteral(BigInteger.TWO)
        assertEquals(carried, entry.bind(listOf(CorePrelude.natLiteral(BigInteger.ONE), carried)).normalizeCall())
        assertContains(assertFailsWith<CoreKernelException> { entry.function }.message.orEmpty(), "needs a checked structural entry")
    }

    @Test fun anIndexedRecursorCannotCaptureItsOuterIndexInTheReusedCases() {
        val function = LName("m.capturedIndex")
        val nat = LymTerm.Const(CorePrelude.NAT)
        val zero = nat.name.child("Zero")
        val next = nat.name.child("Succ")
        val family = LName("m.Stack")
        val base = family.child("empty")
        val push = family.child("push")
        fun stack(n: LymTerm) = LymTerm.App(LymTerm.Const(family), n)
        val stackAt = stack(bound(0))
        val levels = listOf(level(1))
        val motive = LymTerm.Lam(nat, LymTerm.Lam(stackAt, nat))
        val match = SirValue.Match(family, levels, emptyList(), listOf(bound(1)), motive, SirValue.Local(1), listOf(
            SirCase(base, emptyList(), SirValue.IndexUse(0, "depth")),
            SirCase(push, listOf(nat, stackAt, nat), SirValue.RecursiveCall(0, 3, emptyList())),
        ), structuralReturn = true)
        val installed = ModuleInstallation().install("m") {
            inductive(UncheckedInductive(nat.name, type(0), listOf(
                UncheckedConstructor(zero, nat), UncheckedConstructor(next, LymTerm.Pi(nat, nat)),
            )))
            bindNaturalLiterals()
            inductive(UncheckedInductive(family, LymTerm.Pi(nat, type(0)), listOf(
                UncheckedConstructor(base, stack(LymTerm.Const(zero))),
                UncheckedConstructor(push, LymTerm.Pi(nat, LymTerm.Pi(stackAt, stack(LymTerm.App(LymTerm.Const(next), bound(1)))))),
            )))
            val recursor = checkNotNull(environment.lookupInductive(family)).recursor
            val step = LymTerm.Lam(nat, LymTerm.Lam(stackAt, LymTerm.Lam(nat, bound(0))))
            val body = listOf(motive, bound(1), step, bound(1), bound(0))
                .fold(LymTerm.Const(recursor.recursorName, levels) as LymTerm, LymTerm::App)
            val candidate = SirFunction(function, emptyList(), listOf(nat, stackAt), nat, match, 1)
            program(candidate, UncheckedDeclaration(function, LymTerm.Pi(nat, LymTerm.Pi(stackAt, nat)),
                LymTerm.Lam(nat, LymTerm.Lam(stackAt, body))))
        }
        val depth = CorePrelude.natLiteral(BigInteger.ONE)
        val entry = checkNotNull(installed.programOf(function)).specialize(emptyList(), listOf(depth))
        val input = LymTerm.App(LymTerm.App(LymTerm.Const(push), LymTerm.Const(zero)), LymTerm.Const(base))
        assertEquals(depth, entry.bind(listOf(input)).normalizeCall())
        assertContains(assertFailsWith<CoreKernelException> { entry.function }.message.orEmpty(), "needs a checked structural entry")
    }

    @Test fun changingAnIndexCannotChangeAValueCapturedByTheOriginalRecursor() {
        val shade = LymTerm.Const(LName("m.Shade"))
        val light = LymTerm.Const(shade.name.child("light"))
        val dark = LymTerm.Const(shade.name.child("dark"))
        val chain = LymTerm.Const(LName("m.Chain"))
        val end = LymTerm.Const(chain.name.child("end"))
        val step = LymTerm.Const(chain.name.child("step"))
        fun at(index: LymTerm) = LymTerm.App(chain, index)
        val levels = listOf(level(1))
        val motive = LymTerm.Lam(shade, LymTerm.Lam(at(bound(0)), shade))
        val function = LName("m.original")
        val fixed = LName("m.fixed")
        val installed = ModuleInstallation().install("m") {
            inductive(UncheckedInductive(shade.name, type(0), listOf(
                UncheckedConstructor(light.name, shade), UncheckedConstructor(dark.name, shade))))
            inductive(UncheckedInductive(chain.name, LymTerm.Pi(shade, type(0)), listOf(
                UncheckedConstructor(end.name, at(light)), UncheckedConstructor(step.name, LymTerm.Pi(at(light), at(dark))))))
            val recursor = checkNotNull(environment.lookupInductive(chain.name)).recursor
            // The base case returns the outer index, even under the recursive call at light.
            val next = LymTerm.Lam(at(light), LymTerm.Lam(shade, bound(0)))
            val body = listOf(motive, bound(1), next, bound(1), bound(0))
                .fold(LymTerm.Const(recursor.recursorName, levels) as LymTerm, LymTerm::App)
            val match = SirValue.Match(chain.name, levels, emptyList(), listOf(bound(1)), motive, SirValue.Local(1), listOf(
                SirCase(end.name, emptyList(), SirValue.IndexUse(0, "n")),
                SirCase(step.name, listOf(at(light), shade), SirValue.RecursiveCall(0, 2)),
            ), structuralReturn = true)
            val candidate = SirFunction(function, emptyList(), listOf(shade, at(bound(0))), shade, match, 1)
            program(candidate, UncheckedDeclaration(function, LymTerm.Pi(shade, LymTerm.Pi(at(bound(0)), shade)),
                LymTerm.Lam(shade, LymTerm.Lam(at(bound(0)), body))))

            // fixed<i: Shade, saved: Chain<i>>(x: Chain<i>) has a constant
            // base case, but saved cannot follow a recursive change of i.
            val domains = listOf(shade, at(bound(0)), at(bound(1)))
            val closed = listOf(motive, light, next, bound(2), bound(0))
                .fold(LymTerm.Const(recursor.recursorName, levels) as LymTerm, LymTerm::App)
            val selection = SirValue.Match(chain.name, levels, emptyList(), listOf(bound(2)), motive, SirValue.Local(2), listOf(
                SirCase(end.name, emptyList(), SirValue.Constructor(shade.name, light.name)),
                SirCase(step.name, listOf(at(light), shade), SirValue.RecursiveCall(0, 3)),
            ), structuralReturn = true)
            val signature = domains.foldRight(shade as LymTerm) { domain, rest -> LymTerm.Pi(domain, rest) }
            val definition = domains.foldRight(closed) { domain, rest -> LymTerm.Lam(domain, rest) }
            program(SirFunction(fixed, emptyList(), domains, shade, selection, 2), UncheckedDeclaration(fixed, signature, definition))
        }
        val checked = checkNotNull(installed.programOf(function))
        val outer = checked.specialize(emptyList(), listOf(dark))
        assertEquals(dark, outer.bind(listOf(LymTerm.App(step, end))).normalizeCall())
        assertEquals(light, checked.specialize(emptyList(), listOf(light)).bind(listOf(end)).normalizeCall())
        assertContains(assertFailsWith<CoreKernelException> { outer.function }.message.orEmpty(), "needs a checked structural entry")
        val item = LymTerm.App(step, end)
        val saved = checkNotNull(installed.programOf(fixed)).specialize(emptyList(), listOf(dark, item))
        assertEquals(light, saved.bind(listOf(item)).normalizeCall())
        assertContains(assertFailsWith<CoreKernelException> { saved.function }.message.orEmpty(), "needs a checked structural entry")
    }

    private fun keep(postcondition: LymTerm?) =
        SirFunction(name, listOf(universe.id), domains, resultType, SirValue.Local(1), 1, postcondition)

    private fun quantify(body: LymTerm): LymTerm =
        domains.foldRight(body) { domain, tail -> LymTerm.Pi(domain, tail) }

    private fun abstract(body: LymTerm): LymTerm =
        domains.foldRight(body) { domain, tail -> LymTerm.Lam(domain, tail) }

    private fun definition(returned: LymTerm) =
        UncheckedDeclaration(name, quantify(resultType), abstract(returned), universeParameters = sir.universeParameters)

    private fun certificate(
        args: List<LymTerm>,
        postcondition: LymTerm = condition,
        evidence: LymTerm = proof,
    ): UncheckedDeclaration {
        val target: LymTerm = LymTerm.Const(name, listOf(universe))
        val call = args.fold(target, LymTerm::App)
        val type = quantify(LymTerm.Let(resultType, call, postcondition))
        return UncheckedDeclaration(claim, type, abstract(evidence), universeParameters = sir.universeParameters)
    }

    @Test fun projectingAThinCallableRetainsItsCheckedContract() {
        val supplier = ModuleInstallation().install("m") {
            program(sir, definition(bound(1)), certificate(listOf(bound(2), bound(1), bound(0))))
        }
        val surface = supplier.publicationInterface()
        val thin = ModuleInstallation().installInterface("m", emptyList(), emptySet(), supplier.exports, surface)
        val projected = thin.publicationInterface()
        assertSame(surface.signatures.getValue(name), projected.signatures.getValue(name))
        assertEquals(mapOf(name to claim), projected.purePostconditions)

        val store = ModuleInstallation()
        val restored = store.installInterface("m", emptyList(), emptySet(), supplier.exports, projected)
        assertNull(restored.programOf(name))
        store.install("client", listOf(restored)) {
            assertSame(surface.signatures.getValue(name), queryCallable(name))
            assertEquals(claim, queryPurePostcondition(name))
        }
    }

    @Test fun kernelAcceptedSubstitutionsCannotReplaceTheProgramOrItsResultBinding() {
        val store = ModuleInstallation()
        val original = definition(bound(1))
        val originalCertificate = certificate(listOf(bound(2), bound(1), bound(0)))
        val installed = store.install("m") {
            file { program(sir, original, originalCertificate) }
        }
        assertEquals(setOf(name), installed.exports)
        assertSame(sir, installed.programOf(name)?.sir)
        assertNull(installed.typeOf(claim))
        assertFailsWith<CoreKernelException> { installed.replay(claim) }
        installed.replay(name)

        val changedBody = definition(bound(0))
        val changedArguments = certificate(listOf(bound(2), bound(0), bound(1)))
        for ((body, theorem) in listOf(changedBody to originalCertificate, original to changedArguments)) {
            val kernel = LymKernel.create()
            kernel.checkDeclaration(body)
            kernel.checkTheorem(theorem.name, theorem.type, checkNotNull(theorem.value), theorem.universeParameters)
        }
        val badBody = assertFailsWith<CoreKernelException> {
            store.install("m") { program(sir, changedBody, originalCertificate) }
        }
        assertContains(badBody.message.orEmpty(), "does not use the SIR return operand")
        val badArguments = assertFailsWith<ProgramPostconditionException> {
            store.install("m") { program(sir, original, changedArguments) }
        }
        assertContains(badArguments.message.orEmpty(), "changes the program argument order")
        val surface = installed.publicationInterface()
        val changedCore = surface.core.map { entry ->
            if (entry is CoreInterfaceEntry.Signature && entry.name == claim) entry.copy(type = changedArguments.type) else entry
        }
        val changedInterface = PublishedModuleInterface(changedCore, surface.effects, surface.signatures, surface.accessors,
            surface.ghostParameters, purePostconditions = surface.purePostconditions)
        val badImport = assertFailsWith<CoreKernelException> {
            ModuleInstallation().installInterface("m", emptyList(), emptySet(), installed.exports, changedInterface)
        }
        assertContains(badImport.message.orEmpty(), "changes the program argument order")
        val missing = assertFailsWith<ProgramPostconditionException> {
            store.install("m") { program(sir, original) }
        }
        assertContains(missing.message.orEmpty(), "missing certificate")
        val unexpected = assertFailsWith<ProgramPostconditionException> {
            store.install("m") { program(keep(null), original, originalCertificate) }
        }
        assertContains(unexpected.message.orEmpty(), "unexpected certificate")
        assertSame(installed, store.lookup("m"))
        installed.replay(name)
    }

    @Test fun callerCorrespondenceRejectsSwappedSameTypedArguments() {
        val wrapper = LName("m.wrapper")
        val invocation = SirValue.Call(
            name, listOf(universe), listOf(bound(2)), listOf(SirValue.Local(1), SirValue.Local(2)),
        )
        val caller = SirFunction(wrapper, sir.universeParameters, domains, resultType, invocation, genericParameterCount = 1)
        val target: LymTerm = LymTerm.Const(name, listOf(universe))
        val swapped = listOf(bound(2), bound(0), bound(1)).fold(target, LymTerm::App)
        val checkedBody = definition(swapped).copy(name = wrapper)

        LymKernel.create().apply {
            checkDeclaration(definition(bound(1)))
            checkDeclaration(checkedBody)
        }
        val error = assertFailsWith<CoreKernelException> {
            ModuleInstallation().install("m") {
                program(keep(null), definition(bound(1)))
                program(caller, checkedBody)
            }
        }
        assertContains(error.message.orEmpty(), "does not use the SIR return operand")
    }

    @Test fun correspondenceRejectsAWellTypedReplacementOfTheLocalInitializer() {
        val function = LName("m.select")
        val tag = LymTerm.Const(LName("m.Tag"))
        val domains = listOf(tag, tag)
        val sir = SirFunction(function, emptyList(), domains, tag,
            SirValue.Let(tag, SirValue.Local(0), SirValue.Local(2)), 0)
        fun install(initializer: LymTerm) = ModuleInstallation().install("m") {
            inductive(UncheckedInductive(tag.name, type(0), listOf(UncheckedConstructor(tag.name.child("tag"), tag))))
            val signature = domains.foldRight(tag as LymTerm, LymTerm::Pi)
            val body = domains.foldRight(LymTerm.Let(tag, initializer, bound(0)) as LymTerm, LymTerm::Lam)
            program(sir, UncheckedDeclaration(function, signature, body))
        }
        assertSame(sir, install(bound(1)).programOf(function)?.sir)
        assertContains(assertFailsWith<CoreKernelException> {
            install(bound(0))
        }.message.orEmpty(), "does not use the SIR return operand")
    }

    @Test fun identicalLocalInitializersStillRequireTheCheckedProducerSlot() {
        val function = LName("m.select")
        val tag = LymTerm.Const(LName("m.Tag"))
        val firstSlot = 2
        val secondSlot = 3
        val checkedFirstUse = LymTerm.Let(tag, bound(1), bound(4))
        fun install(slot: Int, use: LymTerm) = ModuleInstallation().install("m") {
            inductive(UncheckedInductive(tag.name, type(0), listOf(UncheckedConstructor(tag.name.child("tag"), tag))))
            val domains = listOf(tag, tag)
            val sir = SirFunction(function, emptyList(), domains, tag,
                SirValue.Let(tag, SirValue.Local(0), SirValue.Let(tag, SirValue.Local(0), SirValue.Local(slot))), 0)
            val core = LymTerm.Let(tag, bound(1), LymTerm.Let(tag, bound(2), use))
            val signature = domains.foldRight(tag as LymTerm, LymTerm::Pi)
            val body = domains.foldRight(core as LymTerm, LymTerm::Lam)
            program(sir, UncheckedDeclaration(function, signature, body))
        }
        assertNotNull(install(firstSlot, checkedFirstUse).programOf(function))
        for ((slot, use) in listOf(
            secondSlot to checkedFirstUse,
            firstSlot to LymTerm.Let(tag, bound(1), bound(3)),
        )) {
            val failure = assertFailsWith<CoreKernelException> { install(slot, use) }
            assertContains(failure.message.orEmpty(), "does not use the SIR return operand")
        }
    }

    @Test fun matchCorrespondenceChecksConstructorOrderAndScopedOperands() {
        val tag = LymTerm.Const(LName("m.Tag"))
        val choice = LymTerm.Const(LName("m.Choice"))
        val tags = UncheckedInductive(tag.name, type(0), listOf(
            UncheckedConstructor(tag.name.child("left"), tag), UncheckedConstructor(tag.name.child("right"), tag),
        ))
        val first = choice.name.child("first")
        val second = choice.name.child("second")
        val fields = listOf(tag, tag)
        val choices = UncheckedInductive(choice.name, type(0), listOf(
            UncheckedConstructor(first, fields.foldRight(choice as LymTerm, LymTerm::Pi)),
            UncheckedConstructor(second, LymTerm.Pi(choice, LymTerm.Pi(choice, choice))),
        ))
        val select = LName("m.select")
        val levels = listOf(level(1))
        val motive = LymTerm.Lam(choice, tag)
        val hypotheses = listOf(choice, tag, choice, tag)
        val cases = listOf(SirCase(first, fields, SirValue.Local(1)),
            SirCase(second, hypotheses, SirValue.RecursiveCall(0, 3)))
        fun definition(field: LymTerm, hypothesis: LymTerm = bound(0)): UncheckedDeclaration {
            val recursor: LymTerm = LymTerm.Const(choice.name.child("rec"), levels)
            val body = listOf(motive, fields.foldRight(field, LymTerm::Lam),
                hypotheses.foldRight(hypothesis, LymTerm::Lam), bound(0)).fold(recursor, LymTerm::App)
            return UncheckedDeclaration(select, LymTerm.Pi(choice, tag), LymTerm.Lam(choice, body))
        }
        fun install(arms: List<SirCase>, candidate: UncheckedDeclaration): CheckedModule = ModuleInstallation().install("m") {
            inductive(tags)
            inductive(choices)
            val matched = SirValue.Match(choice.name, levels, emptyList(), emptyList(), motive, SirValue.Local(0), arms)
            program(SirFunction(select, emptyList(), listOf(choice), tag, matched, 0), candidate)
        }
        val actual = definition(bound(1))
        assertNotNull(install(cases, actual).programOf(select))
        val swapped = definition(bound(0))
        val wrongHypothesis = definition(bound(1), bound(2))
        LymKernel.create().apply {
            checkInductive(tags)
            checkInductive(choices)
            checkDeclaration(swapped)
            checkDeclaration(wrongHypothesis.copy(name = select.child("wrongHypothesis")))
        }
        assertContains(assertFailsWith<CoreKernelException> {
            install(cases, swapped)
        }.message.orEmpty(), "does not use the SIR return operand")
        assertContains(assertFailsWith<CoreKernelException> {
            install(cases.reversed(), actual)
        }.message.orEmpty(), "changes the constructor order")
        assertContains(assertFailsWith<CoreKernelException> {
            install(cases, wrongHypothesis)
        }.message.orEmpty(), "changes the induction hypothesis")
    }

    @Test fun mutualMatchMustUseTheSelectedMotiveAndOnlyTheErasedIdentityCompanions() {
        val source = LymTerm.Const(LName("m.Source"))
        val packet = LymTerm.Const(LName("m.Packet"))
        val emit = packet.name.child("emit")
        val ready = source.name.child("ready")
        val types = UncheckedInductiveBlock(listOf(
            UncheckedInductive(source.name, type(0), listOf(UncheckedConstructor(ready, source))),
            UncheckedInductive(packet.name, type(0), listOf(UncheckedConstructor(emit, LymTerm.Pi(source, packet)))),
        ))
        val pick = LName("m.pick")
        val levels = listOf(level(1))
        val proposition = LymTerm.Pi(prop(), LymTerm.Pi(bound(0), bound(1)))
        val identity = LymTerm.Lam(prop(), LymTerm.Lam(bound(0), bound(0)))
        val motive = LymTerm.Lam(packet, source)
        val fields = listOf(source, proposition)
        val branch = SirCase(emit, fields, SirValue.Local(1))
        fun definition(primary: LymTerm = source, other: LymTerm = proposition, evidence: LymTerm = identity): UncheckedDeclaration {
            val recursor: LymTerm = LymTerm.Const(packet.name.child("rec"), levels)
            val body = listOf(LymTerm.Lam(source, other), LymTerm.Lam(packet, primary), evidence,
                fields.foldRight(bound(1), LymTerm::Lam), bound(0)).fold(recursor, LymTerm::App)
            return UncheckedDeclaration(pick, LymTerm.Pi(packet, source), LymTerm.Lam(packet, body))
        }
        fun install(candidate: UncheckedDeclaration, cases: List<SirCase> = listOf(branch)) = ModuleInstallation().install("m") {
            inductives(types, setOf(source.name, packet.name), emptySet(), emptyMap())
            val match = SirValue.Match(packet.name, levels, emptyList(), emptyList(), motive, SirValue.Local(0), cases)
            program(SirFunction(pick, emptyList(), listOf(packet), source, match, 0), candidate)
        }
        assertNotNull(install(definition()).programOf(pick))
        fun reject(candidate: UncheckedDeclaration, reason: String) {
            LymKernel.create().apply {
                checkInductiveBlock(types)
                checkDeclaration(candidate)
            }
            assertContains(assertFailsWith<CoreKernelException> { install(candidate) }.message.orEmpty(), reason)
        }
        reject(definition(primary = LymTerm.Let(type(0), source, bound(0))), "selected motive")
        reject(definition(other = LymTerm.Let(prop(), proposition, bound(0))), "companion motive")
        reject(definition(evidence = LymTerm.Let(proposition, identity, bound(0))), "companion case")
        assertContains(assertFailsWith<CoreKernelException> {
            install(definition(), listOf(SirCase(ready, emptyList(), SirValue.Proof(identity)), branch))
        }.message.orEmpty(), "checked recursor signature")
    }

    @Test fun recordCorrespondenceChecksMemberIdentityAndProofClassification() {
        val data = LymTerm.Const(LName("m.Choice"))
        val left = LymTerm.Const(data.name.child("left"))
        val right = LymTerm.Const(data.name.child("right"))
        val pair = LymTerm.Const(LName("m.Pair"))
        val constructor = pair.name.child("intro")
        val field = pair.name.child("first")
        val selected = LName("m.selected")
        val record = UncheckedRecordClass(pair.name, type(0), listOf(
            UncheckedConstructor(constructor, LymTerm.Pi(data, LymTerm.Pi(data, pair))),
        ), listOf("first", "second"))
        val first = SirValue.Constructor(data.name, left.name)
        val second = SirValue.Constructor(data.name, right.name)
        fun install(projection: LName, firstField: SirValue): CheckedModule = ModuleInstallation().install("m") {
            inductive(lccInductive(data.name.value, type(0)) {
                constructor(left.name.value, data)
                constructor(right.name.value, data)
            })
            inductive(record)
            val getter = checkNotNull(queryRecordAccessor(field)).accessor
            val actual = LymTerm.App(LymTerm.Const(getter), LymTerm.App(LymTerm.App(LymTerm.Const(constructor), left), right))
            val definition = UncheckedDeclaration(selected, data, actual)
            val receiver = SirValue.Constructor(pair.name, constructor, fields = listOf(firstField, second))
            val returned = SirValue.Projection(checkNotNull(queryRecordAccessor(projection)), emptyList(), emptyList(), receiver)
            program(SirFunction(selected, emptyList(), emptyList(), data, returned, 0), definition)
        }
        assertNotNull(install(field, first).programOf(selected))
        assertContains(assertFailsWith<CoreKernelException> {
            install(pair.name.child("second"), first)
        }.message.orEmpty(), "uses a different SIR target")
        assertContains(assertFailsWith<CoreKernelException> {
            install(field, SirValue.Proof(left))
        }.message.orEmpty(), "does not prove a proposition")
    }

    @Test fun publicProgramReportsCertificateTrustAndRejectsAnUnpublishedPostcondition() {
        val store = ModuleInstallation()
        val assumption = LName("m.assumed")
        val definition = definition(bound(1))
        val arguments = listOf(bound(2), bound(1), bound(0))
        val installed = store.install("m", explicitAxioms = setOf(assumption)) {
            define(UncheckedDeclaration(assumption, condition, trusted = true), exported = false)
            program(sir, definition, certificate(arguments, evidence = LymTerm.Const(assumption)))
        }
        assertEquals(setOf(assumption), installed.axiomsOf(name))
        assertNull(installed.axiomsOf(assumption))
        installed.replay(name)

        val thin = ModuleInstallation().installInterface("m", emptyList(), emptySet(), installed.exports, installed.publicationInterface())
        assertEquals(setOf(assumption), thin.axiomsOf(name))
        assertNull(thin.axiomsOf(assumption))
        assertFailsWith<CoreKernelException> { thin.replay(name) }
        assertFailsWith<CoreKernelException> { thin.replayDependencies(name) }

        val unpublished = LName("m.PrivateClaim")
        val privateCondition = LymTerm.Const(unpublished)
        val failure = assertFailsWith<CoreKernelException> {
            store.install("m") {
                define(UncheckedDeclaration(unpublished, prop(), condition), exported = false)
                program(keep(privateCondition), definition, certificate(arguments, postcondition = privateCondition))
            }
        }
        assertContains(failure.message.orEmpty(), "exposes private declaration '$unpublished'")
        assertSame(installed, store.lookup("m"))
    }

    @Test fun executableSpecializationRequiresClosedTypesAndConcreteValues() {
        val data = LymTerm.Const(LName("m.Tag"))
        val leaf = LymTerm.Const(data.name.child("leaf"))
        val next = LymTerm.Const(data.name.child("next"))
        val neutral = LName("m.neutral")
        val installed = ModuleInstallation().install("m", explicitAxioms = setOf(neutral)) {
            inductive(lccInductive(data.name.value, type(0)) {
                constructor(leaf.name.value, data)
                constructor(next.name.value, LymTerm.Pi(data, data))
            })
            define(UncheckedDeclaration(neutral, data, trusted = true))
            program(keep(null), definition(bound(1)))
        }
        val program = checkNotNull(installed.programOf(name))
        val entry = program.specialize(listOf(level(1)), listOf(data))
        assertEquals(listOf(1, 2), entry.function.runtimeParameters.map { it.sourceIndex })
        assertContains(assertFailsWith<CoreKernelException> {
            program.specialize(listOf(universe), listOf(data))
        }.message.orEmpty(), "closed universe arguments")
        assertContains(assertFailsWith<CoreKernelException> {
            program.specialize(listOf(level(1)), listOf(prop())).function
        }.message.orEmpty(), "no supported runtime data type")
        assertContains(assertFailsWith<CoreKernelException> {
            entry.bind(listOf(leaf, LymTerm.Const(neutral)))
        }.message.orEmpty(), "concrete constructor value")
        val tree = LymTerm.App(next, leaf)
        assertEquals(listOf(data, tree, leaf), entry.bind(listOf(tree, leaf)).arguments)
    }

    @Test fun aUniformIndexedCalleeCanBePreparedForExecution() {
        val data = LymTerm.Const(LName("m.Tag"))
        val value = LymTerm.Const(data.name.child("value"))
        val packed = LymTerm.Const(LName("m.Packed"))
        val pack = packed.name.child("pack")
        val packedType = LymTerm.App(packed, value)
        val packedValue = LymTerm.App(LymTerm.Const(pack), value)
        val helper = LName("m.helper")
        val wrapper = LName("m.wrapper")
        val helperSir = SirFunction(helper, emptyList(), listOf(packedType), data, SirValue.Constructor(data.name, value.name), 0)
        val call = SirValue.Call(helper, emptyList(), emptyList(),
            listOf(SirValue.Constructor(packed.name, pack, fields = listOf(SirValue.Constructor(data.name, value.name)))))
        val wrapperSir = SirFunction(wrapper, emptyList(), emptyList(), data, call, 0)
        val installed = ModuleInstallation().install("m") {
            inductive(lccInductive(data.name.value, type(0)) { constructor(value.name.value, data) })
            val constructorType = LymTerm.Pi(data, LymTerm.App(packed, bound(0)))
            inductive(UncheckedInductive(packed.name, LymTerm.Pi(data, type(0)),
                listOf(UncheckedConstructor(pack, constructorType))))
            program(helperSir, UncheckedDeclaration(helper, LymTerm.Pi(packedType, data), LymTerm.Lam(packedType, value)),
                exported = false)
            program(wrapperSir, UncheckedDeclaration(wrapper, data, LymTerm.App(LymTerm.Const(helper), packedValue)))
        }

        val checked = checkNotNull(installed.programOf(wrapper))
        val entry = checked.specialize(emptyList(), emptyList())
        assertEquals(value, entry.bind(emptyList()).normalizeCall())
        val function = entry.function
        val runtime = function.runtimeCall(call)
        assertEquals(helper, runtime.target.name)
        val parameter = runtime.target.runtimeParameters.single()
        val layout = assertIs<RuntimeDataType>(parameter.type)
        assertEquals(packed.name, layout.name)
        val argument = assertIs<SirValue.Constructor>(runtime.arguments.single())
        val construction = function.construction(argument, function.valueScope)
        assertEquals(layout, construction.type)
        assertEquals(listOf(RuntimeField(0, function.resultType)), construction.constructor.fields)
        assertEquals(argument.fields, construction.operands)
    }

    @Test fun aLogicalCallerCanPublishBeforeItsCalleeHasAnExecutableSignature() {
        val data = LymTerm.Const(LName("m.Tag"))
        val value = LymTerm.Const(data.name.child("value"))
        val delay = LymTerm.Const(LName("m.Delay"))
        val delayType = LymTerm.App(delay, value)
        val now = delay.name.child("now")
        val later = delay.name.child("later")
        val helper = LName("m.helper")
        val wrapper = LName("m.wrapper")
        val helperSir = SirFunction(helper, emptyList(), listOf(delayType), data, SirValue.Constructor(data.name, value.name), 0)
        val call = SirValue.Call(helper, emptyList(), emptyList(), listOf(SirValue.Constructor(delay.name, now)))
        val wrapperSir = SirFunction(wrapper, emptyList(), emptyList(), data, call, 0)
        val installed = ModuleInstallation().install("m") {
            inductive(lccInductive(data.name.value, type(0)) { constructor(value.name.value, data) })
            inductive(UncheckedInductive(delay.name, LymTerm.Pi(data, type(0)), listOf(
                UncheckedConstructor(now, delayType),
                UncheckedConstructor(later, LymTerm.Pi(LymTerm.Pi(data, delayType), delayType)),
            )))
            program(helperSir, UncheckedDeclaration(helper, LymTerm.Pi(delayType, data), LymTerm.Lam(delayType, value)),
                exported = false)
            program(wrapperSir, UncheckedDeclaration(wrapper, data, LymTerm.App(LymTerm.Const(helper), LymTerm.Const(now))))
        }

        val entry = checkNotNull(installed.programOf(wrapper)).specialize(emptyList(), emptyList())
        assertEquals(value, entry.bind(emptyList()).normalizeCall())
        assertContains(assertFailsWith<CoreKernelException> {
            entry.function
        }.message.orEmpty(), "'$helper': parameter 1 has no supported runtime data type")
    }
}
