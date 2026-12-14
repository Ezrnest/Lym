package lymc.elab

import lymc.core.LName
import lymc.core.LymKernel
import lymc.core.LymTerm
import lymc.core.UncheckedDeclaration
import lymc.core.type
import lymc.core.universeParam
import lymc.frontend.SourceFile
import lymc.frontend.ast.FunDecl
import lymc.signature.CallableSignature
import lymc.sir.EffectCallSignature
import lymc.sir.EffectCore
import lymc.sir.NominalAllocationOperand
import lymc.sir.SirEffectTerminator
import lymc.sir.SirValue
import kotlin.test.Test
import kotlin.test.assertContains
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertIs

class NamedCallElaborationTest {
    @Test fun directCallsCheckGhostArgumentsInTheLogicalPhase() {
        val source = parseLogic(SourceFile("GhostArguments.lym", """
            public inductive class Tag: Type { case mark: Tag }
            public ghost fun stamp(value: Tag): Tag = value
            public fun keep(ghost audit: Tag, value: Tag): Tag #total = value
            public fun entry(value: Tag): Tag #total = keep(stamp(value), value)
            public fun leak(ghost audit: Tag): Tag #total = audit
            public fun effectEntry(value: Tag): Tag #nothrow = keep(stamp(value), value)
        """.trimIndent()))
        val elaborator = SourceElaborator(source)
        val kernel = LymKernel.create()
        val signatures = mutableMapOf<LName, CallableSignature>()
        fun elaborate(index: Int) = elaborator.elaborate(source.declarations[index], kernel, signatures::get, { null })
        kernel.checkInductive(assertIs<DeclarationCandidate.Inductive>(elaborate(0)).inductive)
        val stamp = assertIs<DeclarationCandidate.Definition>(elaborate(1))
        kernel.checkDeclaration(stamp.declaration)
        signatures[stamp.declaration.name] = checkNotNull(stamp.callSignature)
        val keep = assertIs<DeclarationCandidate.Program>(elaborate(2))
        kernel.checkDeclaration(keep.definition)
        signatures[keep.definition.name] = keep.sir.callSignature

        assertEquals(listOf(0), keep.sir.ghostParameters)
        val entry = assertIs<DeclarationCandidate.Program>(elaborate(3))
        val call = assertIs<SirValue.Call>(entry.sir.returned)
        assertIs<SirValue.Ghost>(call.arguments.first())
        assertEquals(SirValue.Local(0), call.arguments[1])
        assertContains(assertFailsWith<LogicDiagnostic> { elaborate(4) }.message.orEmpty(), "ghost binding 'audit'")
        val effect = assertIs<DeclarationCandidate.EffectProgram>(elaborate(5))
        val evaluations = effect.sir.blocks.mapNotNull { (it.end as? SirEffectTerminator.Evaluate)?.value }
        val effectCall = assertIs<SirValue.Call>(evaluations.single())
        assertIs<SirValue.Ghost>(effectCall.arguments.first())
        assertEquals(SirValue.Local(2), effectCall.arguments[1])
    }

    @Test fun ordinaryAndRegisteredCallsShareOrderedLexicalCandidates() {
        val source = parseLogic(SourceFile("Calls.lym", """
            public inductive class Tag: Type { case mark: Tag }
            public fun identity(value: Tag): Tag #total = value
            public fun pureEntry(value: Tag): Tag #total = pick(value)
            public fun effectEntry(value: Tag): Tag #nothrow = run(value)
            public fun ambiguous(value: Tag): Tag #nothrow = either(value)
            public fun pureShadow(pick: Tag -> Tag, value: Tag): Tag #total = pick(value)
            public fun effectShadow(run: Tag, value: Tag): Tag #nothrow = run(value)
        """.trimIndent()))
        val identity = logicSymbols(source, source.declarations[1]).single().name
        val worker = LName("workers.echo")
        val other = LName("workers.other")
        val imports = mapOf(
            "pick" to listOf(LogicNameBinding(identity), LogicNameBinding(identity)),
            "run" to listOf(LogicNameBinding(worker), LogicNameBinding(worker)),
            "either" to listOf(LogicNameBinding(worker), LogicNameBinding(other), LogicNameBinding(worker)),
        )
        val tag = LymTerm.Const(LName("Tag"))
        val effectSignature = EffectCallSignature(worker, listOf(tag), tag, LymTerm.Const(worker),
            LymTerm.Const(LName("lym.program.computation.PublishedCode.owner")))
        val lookups = mutableListOf<Pair<String, List<LName>>>()
        val effectQueries = mutableListOf<LName>()
        val kernel = LymKernel.create()
        val elaborator = SourceElaborator(source, imports, onLookup = { spelling, _, targets -> lookups += spelling to targets })
        val family = assertIs<DeclarationCandidate.Inductive>(elaborator.elaborate(source.declarations[0], kernel, { null }, { null }))
        kernel.checkInductive(family.inductive)
        val target = assertIs<DeclarationCandidate.Program>(elaborator.elaborate(source.declarations[1], kernel, { null }, { null }))
        kernel.checkDeclaration(target.definition)

        fun elaborate(index: Int): DeclarationCandidate = elaborator.elaborate(source.declarations[index], kernel,
            checkedCallable = { if (it == identity) target.sir.callSignature else null },
            checkedAccessor = { null },
            effectCall = { name ->
                effectQueries += name
                effectSignature.takeIf { it.name == name }
            })

        val ordinary = assertIs<DeclarationCandidate.Program>(elaborate(2))
        assertEquals(identity, assertIs<SirValue.Call>(ordinary.sir.returned).name)
        val effect = assertIs<DeclarationCandidate.EffectProgram>(elaborate(3))
        val invocation = effect.sir.blocks.mapNotNull { it.end as? SirEffectTerminator.Invoke }.single()
        assertEquals(worker, invocation.target)
        val failure = assertFailsWith<LogicDiagnostic> { elaborate(4) }
        assertContains(failure.message.orEmpty(), "ambiguous logical name 'either'")
        val shadowed = assertIs<DeclarationCandidate.Program>(elaborate(5))
        assertIs<SirValue.Apply>(shadowed.sir.returned)
        val localFailure = assertFailsWith<LogicDiagnostic> { elaborate(6) }
        assertContains(localFailure.message.orEmpty(), "program application needs a function value")
        assertEquals(listOf(worker), effectQueries)
        assertEquals(listOf("pick" to listOf(identity), "run" to listOf(worker), "either" to listOf(worker, other)),
            lookups.filter { it.first in imports })
    }

    @Test fun namedEffectArgumentsEvaluateInSourceOrderAndPassInDeclarationOrder() {
        val source = parseLogic(SourceFile("NamedEffectArguments.lym", """
            public inductive class Tag: Type { case mark: Tag }
            public fun entry(first: Tag, second: Tag): Tag #nothrow =
                choose(right = fetchRight(second), left = fetchLeft(first))
            public fun unknown(first: Tag, second: Tag): Tag #nothrow =
                choose(right = fetchRight(second), other = fetchLeft(first))
            public fun repeated(first: Tag, second: Tag): Tag #nothrow =
                choose(fetchLeft(first), left = fetchRight(second))
        """.trimIndent()))
        val tag = LymTerm.Const(LName("Tag"))
        val left = LName("workers.left")
        val right = LName("workers.right")
        val choose = LName("workers.pick")
        val owner = LymTerm.Const(LName("lym.program.computation.PublishedCode.owner"))
        val workers = mapOf(left to listOf(tag), right to listOf(tag), choose to listOf(tag, tag)).mapValues { (name, args) ->
            EffectCallSignature(name, args, tag, LymTerm.Const(name), owner)
        }
        val imports = mapOf(
            "fetchLeft" to listOf(LogicNameBinding(left)),
            "fetchRight" to listOf(LogicNameBinding(right)),
            "choose" to listOf(LogicNameBinding(choose, parameterNames = listOf("left", "right"))),
        )
        val kernel = LymKernel.create()
        val elaborator = SourceElaborator(source, imports)
        val family = assertIs<DeclarationCandidate.Inductive>(elaborator.elaborate(source.declarations.first(), kernel, { null }, { null }))
        kernel.checkInductive(family.inductive)

        fun elaborate(index: Int) = elaborator.elaborate(source.declarations[index], kernel, { null }, { null }, effectCall = workers::get)

        val entry = assertIs<DeclarationCandidate.EffectProgram>(elaborate(1))
        val calls = entry.sir.blocks.mapNotNull { it.end as? SirEffectTerminator.Invoke }
        assertEquals(listOf(right, left, choose), calls.map { it.target })
        assertEquals(listOf(SirValue.Local(3)), calls[0].arguments)
        assertEquals(listOf(SirValue.Local(2)), calls[1].arguments)
        assertEquals(listOf(SirValue.Local(5), SirValue.Local(4)), calls[2].arguments)

        val unknown = assertFailsWith<LogicDiagnostic> { elaborate(2) }
        assertContains(unknown.message.orEmpty(), "unknown argument 'other' for 'workers.pick'")
        val repeated = assertFailsWith<LogicDiagnostic> { elaborate(3) }
        assertContains(repeated.message.orEmpty(), "argument 'left' was already supplied")
    }

    @Test fun namedNominalArgumentsEvaluateInSourceOrderAndAllocateInDeclarationOrder() {
        val source = parseLogic(SourceFile("NamedAllocation.lym", """
            public inductive class Tag: Type { case mark: Tag }
            public class Slots(var left: Tag, var right: Tag)
            public fun entry(first: Tag, second: Tag): Slots #nothrow =
                Slots(right = fetchRight(second), left = fetchLeft(first))
            public fun unknown(first: Tag, second: Tag): Slots #nothrow =
                Slots(right = fetchRight(second), other = fetchLeft(first))
            public fun repeated(first: Tag, second: Tag): Slots #nothrow =
                Slots(fetchLeft(first), left = fetchRight(second))
        """.trimIndent()))
        val tag = LymTerm.Const(LName("Tag"))
        val left = LName("workers.left")
        val right = LName("workers.right")
        val owner = LymTerm.Const(LName("lym.program.computation.PublishedCode.owner"))
        val workers = listOf(left, right).associateWith { EffectCallSignature(it, listOf(tag), tag, LymTerm.Const(it), owner) }
        val kernel = LymKernel.create()
        val elaborator = SourceElaborator(source, mapOf(
            "fetchLeft" to listOf(LogicNameBinding(left)), "fetchRight" to listOf(LogicNameBinding(right)),
        ))
        val family = assertIs<DeclarationCandidate.Inductive>(elaborator.elaborate(source.declarations[0], kernel, { null }, { null }))
        kernel.checkInductive(family.inductive)
        // Supply the nominal layout names that the module installer normally provides.
        kernel.checkDeclaration(UncheckedDeclaration(LName("lym.program.heap.separatedObjectFieldLayoutFromProduct"), type(0), tag))
        val nominal = assertIs<DeclarationCandidate.NominalClass>(elaborator.elaborate(source.declarations[1], kernel, { null }, { null }))
        val slots = LymTerm.Const(nominal.name)
        kernel.checkDeclaration(UncheckedDeclaration(nominal.name, type(0), tag))
        val system = type(universeParam(0))
        val cell = type(universeParam(1))
        kernel.checkDeclaration(UncheckedDeclaration(EffectCore.reference, LymTerm.Pi(system, LymTerm.Pi(cell, type(0))),
            LymTerm.Lam(system, LymTerm.Lam(cell, tag)), universeParameters = listOf(0, 1)))
        kernel.checkDeclaration(UncheckedDeclaration(EffectCore.objectValue, LymTerm.Pi(tag, type(0)), LymTerm.Lam(tag, tag),
            universeParameters = listOf(0)))
        val allocation = NominalAllocationOperand(slots, nominal.recipe.parameters,
            LymTerm.Const(LName("Tag.mark")), LymTerm.Const(nominal.name.child("body")),
            LymTerm.Const(nominal.name.child("reference")), LymTerm.Const(nominal.name.child("address")))
        fun elaborate(index: Int) = elaborator.elaborate(source.declarations[index], kernel, { null }, { null },
            isNominalClass = { it == nominal.name }, nominalAllocation = { _, target -> allocation.takeIf { target == slots } },
            effectCall = workers::get)

        val entry = assertIs<DeclarationCandidate.EffectProgram>(elaborate(2))
        val blocks = entry.sir.blocks.map { it.end }
        assertEquals(4, blocks.size)
        val (first, second, allocate) = blocks
        assertEquals(right, assertIs<SirEffectTerminator.Invoke>(first).target)
        assertEquals(left, assertIs<SirEffectTerminator.Invoke>(second).target)
        assertEquals(listOf(SirValue.Local(5), SirValue.Local(4)),
            assertIs<SirEffectTerminator.AllocateObject>(allocate).arguments)
        assertContains(assertFailsWith<LogicDiagnostic> { elaborate(3) }.message.orEmpty(), "unknown argument 'other' for 'Slots'")
        assertContains(assertFailsWith<LogicDiagnostic> { elaborate(4) }.message.orEmpty(), "argument 'left' was already supplied")
    }

    @Test fun recursivePeersUseTheSelectedMembersAuthoredLabelsAndContextSlots() {
        val source = parseLogic(SourceFile("NamedPeerArguments.lym", """
            public inductive class Tag: Type { case mark: Tag }
            mutual {
                public fun first(x: Tag, context chosen: Tag, y: Tag): Tag = second(b = x, a = y)
                private fun second(a: Tag, context chosen: Tag, b: Tag): Tag = first(b, a, y = a)
            }
        """.trimIndent()))
        val kernel = LymKernel.create()
        val elaborator = SourceElaborator(source)
        val family = assertIs<DeclarationCandidate.Inductive>(elaborator.elaborate(source.declarations.first(), kernel, { null }, { null }))
        kernel.checkInductive(family.inductive)

        val (first, second) = elaborator.elaborateEffectGroup(source.declarations.filterIsInstance<FunDecl>(), kernel, { null }, { null })
        val firstCall = first.sir.blocks.mapNotNull { it.end as? SirEffectTerminator.Invoke }.single()
        val secondCall = second.sir.blocks.mapNotNull { it.end as? SirEffectTerminator.Invoke }.single()
        assertEquals(second.sir.name, firstCall.target)
        assertEquals(first.sir.name, secondCall.target)
        assertEquals(listOf(SirValue.Local(4), SirValue.Local(3), SirValue.Local(2)), firstCall.arguments)
        assertEquals(listOf(SirValue.Local(4), SirValue.Local(2), SirValue.Local(2)), secondCall.arguments)
    }

    @Test fun pureCallConsumesEachEffectArgumentReplyInSourceOrder() {
        val source = parseLogic(SourceFile("EffectArguments.lym", """
            public inductive class Tag: Type { case mark: Tag }
            public inductive class Other: Type { case mark: Other }
            public fun keep<A: Type>(left: A, right: A): A #total = left
            public fun entry(first: Tag, second: Tag): Tag #nothrow {
                val saved = keep(fetchLeft(first), fetchRight(second))
                return saved
            }
            public fun invalid(first: Tag, second: Tag): Tag #nothrow {
                val saved = keep(fetchLeft(first), fetchOther(second))
                return saved
            }
            public fun named(first: Tag, second: Tag): Tag #nothrow =
                keep(right = fetchRight(second), left = fetchLeft(first))
        """.trimIndent()))
        val (tagDeclaration, otherDeclaration, keepDeclaration, entryDeclaration, invalidDeclaration) = source.declarations
        val tag = LymTerm.Const(LName("Tag"))
        val left = LName("workers.left")
        val right = LName("workers.right")
        val other = LName("workers.other")
        val workers = mapOf(left to tag, right to tag, other to LymTerm.Const(LName("Other"))).mapValues { (name, result) ->
            EffectCallSignature(name, listOf(tag), result, LymTerm.Const(name),
                LymTerm.Const(LName("lym.program.computation.PublishedCode.owner")))
        }
        val imports = mapOf("fetchLeft" to left, "fetchRight" to right, "fetchOther" to other)
            .mapValues { (_, name) -> listOf(LogicNameBinding(name)) }
        val kernel = LymKernel.create()
        val elaborator = SourceElaborator(source, imports)
        for (declaration in listOf(tagDeclaration, otherDeclaration)) {
            val candidate = assertIs<DeclarationCandidate.Inductive>(elaborator.elaborate(declaration, kernel, { null }, { null }))
            kernel.checkInductive(candidate.inductive)
        }
        val keep = assertIs<DeclarationCandidate.Program>(elaborator.elaborate(keepDeclaration, kernel, { null }, { null }))
        kernel.checkDeclaration(keep.definition)
        val keepName = keep.definition.name
        val checkedCallable = { name: LName -> keep.sir.callSignature.takeIf { name == keepName } }

        val entry = assertIs<DeclarationCandidate.EffectProgram>(elaborator.elaborate(entryDeclaration, kernel,
            checkedCallable, { null }, effectCall = workers::get))
        val blocks = entry.sir.blocks
        assertEquals(4, blocks.size)
        assertEquals(listOf(null, tag, tag, tag), blocks.map { it.replyType })
        val first = assertIs<SirEffectTerminator.Invoke>(blocks[0].end)
        val second = assertIs<SirEffectTerminator.Invoke>(blocks[1].end)
        assertEquals(left, first.target)
        assertEquals(right, second.target)
        assertEquals(listOf(SirValue.Local(2)), first.arguments)
        assertEquals(listOf(SirValue.Local(3)), second.arguments)

        val evaluation = assertIs<SirEffectTerminator.Evaluate>(blocks[2].end)
        assertEquals(tag, evaluation.result)
        assertEquals(listOf(1, 2, 3), listOf(first.next.target, second.next.target, evaluation.next.target))
        val call = assertIs<SirValue.Call>(evaluation.value)
        assertEquals(keepName, call.name)
        assertEquals(listOf(tag), call.genericArguments)
        assertEquals(listOf(SirValue.Local(4), SirValue.Local(5)), call.arguments)
        assertEquals(SirValue.Local(6), assertIs<SirEffectTerminator.Return>(blocks[3].end).value)

        val named = assertIs<DeclarationCandidate.EffectProgram>(elaborator.elaborate(source.declarations.last(), kernel,
            checkedCallable, { null }, effectCall = workers::get))
        val operations = named.sir.blocks.map { it.end }
        assertEquals(listOf(right, left), operations.filterIsInstance<SirEffectTerminator.Invoke>().map { it.target })
        val selected = assertIs<SirValue.Call>(assertIs<SirEffectTerminator.Evaluate>(operations[2]).value)
        assertEquals(listOf(SirValue.Local(5), SirValue.Local(4)), selected.arguments)

        val failure = assertFailsWith<LogicDiagnostic> {
            elaborator.elaborate(invalidDeclaration, kernel, checkedCallable, { null }, effectCall = workers::get)
        }
        assertContains(failure.message.orEmpty(), "type mismatch")
    }

    @Test fun orderedPureArgumentKeepsItsDefinitionForAnIndexedPrecondition() {
        val source = parseLogic(SourceFile("IndexedArguments.lym", """
            public inductive class Tag: Type { case mark: Tag }
            public inductive class FactAt<value: Tag>: Prop { case holds(value: Tag): FactAt<value> }
            public fun keep(first: Tag, second: Tag): Tag #total #requires static { valid: FactAt<first> } = second
            public fun entry(input: Tag): Tag #nothrow =
                keep(Tag.mark, fetch(input)) using (valid = FactAt.holds(Tag.mark))
        """.trimIndent()))
        val worker = LName("workers.fetch")
        val tag = LymTerm.Const(LName("Tag"))
        val effect = EffectCallSignature(worker, listOf(tag), tag, LymTerm.Const(worker),
            LymTerm.Const(LName("lym.program.computation.PublishedCode.owner")))
        val kernel = LymKernel.create()
        val elaborator = SourceElaborator(source, mapOf("fetch" to listOf(LogicNameBinding(worker))))
        val (tagDeclaration, factDeclaration, keepDeclaration, entryDeclaration) = source.declarations
        for (declaration in listOf(tagDeclaration, factDeclaration)) {
            val family = assertIs<DeclarationCandidate.Inductive>(elaborator.elaborate(declaration, kernel, { null }, { null }))
            kernel.checkInductive(family.inductive)
        }
        val keep = assertIs<DeclarationCandidate.Program>(elaborator.elaborate(keepDeclaration, kernel, { null }, { null }))
        kernel.checkDeclaration(keep.definition)
        val entry = assertIs<DeclarationCandidate.EffectProgram>(elaborator.elaborate(entryDeclaration, kernel,
            checkedCallable = { name -> keep.sir.callSignature.takeIf { name == keep.sir.name } },
            checkedAccessor = { null },
            effectCall = { name -> effect.takeIf { name == worker } },
        ))
        val blocks = entry.sir.blocks
        assertEquals(4, blocks.size)
        assertIs<SirValue.Constructor>(assertIs<SirEffectTerminator.Evaluate>(blocks[0].end).value)
        assertEquals(worker, assertIs<SirEffectTerminator.Invoke>(blocks[1].end).target)
        val application = assertIs<SirValue.Call>(assertIs<SirEffectTerminator.Evaluate>(blocks[2].end).value)
        assertEquals(listOf(SirValue.Local(3), SirValue.Local(4)), application.arguments.take(2))
        assertIs<SirValue.Proof>(application.arguments.last())
    }

    @Test fun onlyTheSelectedOverloadContributesItsReceiverAndArgumentEvaluations() {
        val source = parseLogic(SourceFile("EffectMembers.lym", """
            public inductive class Tag: Type { case mark: Tag }
            public inductive class Other: Type { case mark: Other }
            public fun choose(this: Tag, value: Tag): Tag #total = value
            public fun choose(this: Tag, value: Other): Tag #total = this
            public fun entry(input: Tag): Tag #nothrow = getReceiver(input).choose(getArgument(input))
        """.trimIndent()))
        val tag = LymTerm.Const(LName("Tag"))
        val receiver = LName("workers.receiver")
        val argument = LName("workers.argument")
        val owner = LymTerm.Const(LName("lym.program.computation.PublishedCode.owner"))
        val workers = mapOf(
            receiver to EffectCallSignature(receiver, listOf(tag), tag, LymTerm.Const(receiver), owner),
            argument to EffectCallSignature(argument, listOf(tag), LymTerm.Const(LName("Other")), LymTerm.Const(argument), owner),
        )
        val imports = mapOf("getReceiver" to listOf(LogicNameBinding(receiver)), "getArgument" to listOf(LogicNameBinding(argument)))
        val kernel = LymKernel.create()
        val elaborator = SourceElaborator(source, imports)
        for (declaration in source.declarations.take(2)) {
            val family = assertIs<DeclarationCandidate.Inductive>(elaborator.elaborate(declaration, kernel, { null }, { null }))
            kernel.checkInductive(family.inductive)
        }
        val methods = source.declarations.subList(2, 4).map { declaration ->
            val method = assertIs<DeclarationCandidate.Program>(elaborator.elaborate(declaration, kernel, { null }, { null }))
            kernel.checkDeclaration(method.definition)
            method.sir
        }
        val signatures = methods.associate { it.name to it.callSignature }
        val entry = assertIs<DeclarationCandidate.EffectProgram>(elaborator.elaborate(source.declarations.last(), kernel,
            checkedCallable = signatures::get, checkedAccessor = { null }, effectCall = workers::get,
        ))
        val blocks = entry.sir.blocks
        assertEquals(4, blocks.size)
        val first = assertIs<SirEffectTerminator.Invoke>(blocks[0].end)
        val second = assertIs<SirEffectTerminator.Invoke>(blocks[1].end)
        val evaluation = assertIs<SirEffectTerminator.Evaluate>(blocks[2].end)
        val call = assertIs<SirValue.Call>(evaluation.value)
        assertEquals(listOf(receiver, argument), listOf(first.target, second.target))
        assertEquals(listOf(1, 2, 3), listOf(first.next.target, second.next.target, evaluation.next.target))
        assertEquals(methods[1].name, call.name)
        assertEquals(listOf(SirValue.Local(3), SirValue.Local(4)), call.arguments)
        assertEquals(SirValue.Local(5), assertIs<SirEffectTerminator.Return>(blocks[3].end).value)
    }

    @Test fun aProducedFunctionIsEvaluatedBeforeItsEffectArgument() {
        val source = parseLogic(SourceFile("EffectClosure.lym", """
            public inductive class Tag: Type { case mark: Tag }
            public fun make(saved: Tag): Tag -> Tag #total = { value: Tag -> saved }
            public fun entry(input: Tag): Tag #nothrow = make(input)(fetch(input))
        """.trimIndent()))
        val tag = LymTerm.Const(LName("Tag"))
        val fetch = LName("workers.fetch")
        val worker = EffectCallSignature(fetch, listOf(tag), tag, LymTerm.Const(fetch),
            LymTerm.Const(LName("lym.program.computation.PublishedCode.owner")))
        val kernel = LymKernel.create()
        val elaborator = SourceElaborator(source, mapOf("fetch" to listOf(LogicNameBinding(fetch))))
        val family = assertIs<DeclarationCandidate.Inductive>(elaborator.elaborate(source.declarations[0], kernel, { null }, { null }))
        kernel.checkInductive(family.inductive)
        val factory = assertIs<DeclarationCandidate.Program>(elaborator.elaborate(source.declarations[1], kernel, { null }, { null }))
        kernel.checkDeclaration(factory.definition)
        val entry = assertIs<DeclarationCandidate.EffectProgram>(elaborator.elaborate(source.declarations[2], kernel,
            checkedCallable = { name -> factory.sir.callSignature.takeIf { name == factory.sir.name } },
            checkedAccessor = { null },
            effectCall = { name -> worker.takeIf { name == fetch } },
        ))
        val blocks = entry.sir.blocks
        assertEquals(4, blocks.size)
        val producer = assertIs<SirEffectTerminator.Evaluate>(blocks[0].end)
        assertEquals(factory.sir.name, assertIs<SirValue.Call>(producer.value).name)
        assertEquals(fetch, assertIs<SirEffectTerminator.Invoke>(blocks[1].end).target)
        val invocation = assertIs<SirValue.Apply>(assertIs<SirEffectTerminator.Evaluate>(blocks[2].end).value)
        assertEquals(SirValue.Local(3), invocation.function)
        assertEquals(listOf(SirValue.Local(4)), invocation.arguments)
        assertEquals(SirValue.Local(5), assertIs<SirEffectTerminator.Return>(blocks[3].end).value)
    }

    @Test fun aRegisteredFactoryReplyIsTheFunctionAppliedAfterTheNextRequest() {
        val source = parseLogic(SourceFile("RegisteredFactory.lym", """
            public inductive class Tag: Type { case mark: Tag }
            public fun capture(saved: Tag): Tag -> Tag #total = { value: Tag -> saved }
            public fun provide(input: Tag): Tag -> Tag #nothrow {
                val captured = fetch(input)
                return capture(captured)
            }
            public fun entry(input: Tag): Tag #nothrow = provide(input)(fetch(input))
        """.trimIndent()))
        val (tagDeclaration, captureDeclaration, providerDeclaration, entryDeclaration) = source.declarations
        val tag = LymTerm.Const(LName("Tag"))
        val fetch = LName("workers.fetch")
        val owner = LymTerm.Const(LName("lym.program.computation.PublishedCode.owner"))
        val worker = EffectCallSignature(fetch, listOf(tag), tag, LymTerm.Const(fetch), owner)
        val kernel = LymKernel.create()
        val elaborator = SourceElaborator(source, mapOf("fetch" to listOf(LogicNameBinding(fetch))))
        val family = assertIs<DeclarationCandidate.Inductive>(elaborator.elaborate(tagDeclaration, kernel, { null }, { null }))
        kernel.checkInductive(family.inductive)
        val capture = assertIs<DeclarationCandidate.Program>(elaborator.elaborate(captureDeclaration, kernel, { null }, { null }))
        kernel.checkDeclaration(capture.definition)
        val provider = assertIs<DeclarationCandidate.EffectProgram>(elaborator.elaborate(providerDeclaration, kernel,
            checkedCallable = { name -> capture.sir.callSignature.takeIf { name == capture.sir.name } },
            checkedAccessor = { null }, effectCall = { name -> worker.takeIf { name == fetch } },
        )).sir
        val provided = assertIs<SirEffectTerminator.Evaluate>(provider.blocks[1].end)
        assertEquals(LymTerm.Pi(tag, tag), provided.result)
        assertEquals(listOf(SirValue.Local(3)), assertIs<SirValue.Call>(provided.value).arguments)
        assertEquals(SirValue.Local(4), assertIs<SirEffectTerminator.Return>(provider.blocks[2].end).value)

        val factory = EffectCallSignature(provider.name, provider.parameterTypes, provider.returnType, LymTerm.Const(provider.name), owner)
        val targets = mapOf(fetch to worker, provider.name to factory)
        val entry = assertIs<DeclarationCandidate.EffectProgram>(elaborator.elaborate(entryDeclaration, kernel,
            checkedCallable = { null }, checkedAccessor = { null }, effectCall = targets::get,
        )).sir
        assertEquals(4, entry.blocks.size)
        assertEquals(provider.name, assertIs<SirEffectTerminator.Invoke>(entry.blocks[0].end).target)
        assertEquals(fetch, assertIs<SirEffectTerminator.Invoke>(entry.blocks[1].end).target)
        val application = assertIs<SirValue.Apply>(assertIs<SirEffectTerminator.Evaluate>(entry.blocks[2].end).value)
        assertEquals(SirValue.Local(3), application.function)
        assertEquals(listOf(SirValue.Local(4)), application.arguments)
        assertEquals(SirValue.Local(5), assertIs<SirEffectTerminator.Return>(entry.blocks[3].end).value)
    }
}
