package lymc.mir

import java.math.BigInteger
import kotlin.test.Test
import kotlin.test.assertContains
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith

class MirEffectProgramTest {
    private val falseValue = MirValue.Constructor(MirBuiltinScalars.booleanType, MirConstructor(MirBuiltinScalars.falseConstructor))

    @Test fun anArrayFieldSlotRequiresItsRetainedSizeAndElementType() {
        val natural = MirBuiltinScalars.naturalType
        val indexType = MirDataType("fixture.Index", MirRecord(MirConstructor("fixture.Index.intro", listOf(MirBuiltinScalars.sizeType))))
        val arrayType = MirDataType("fixture.Array", MirArray(natural))
        val owner = MirNominalType("fixture.Box")
        val field = MirEffectField(owner, "contents", MirEffectType.Data(arrayType))
        val parameters = listOf(MirEffectType.Nominal(owner), MirEffectType.Data(indexType)).mapIndexed(::MirEffectBinding)
        val receiver = MirValue.BlockLocal(0)
        val size = MirValue.ReadField(indexType, 0, MirValue.BlockLocal(1))
        val replacement = MirValue.Natural(MirBuiltinScalars.naturalType, BigInteger.ONE)
        val read = MirEffectInstruction.ReadArrayField(MirEffectBinding(2, MirEffectType.Data(natural)), field, receiver, size)
        val update = MirEffectInstruction.UpdateArrayField(field, receiver, size, replacement)
        fun program(read: MirEffectInstruction.ReadArrayField, update: MirEffectInstruction.UpdateArrayField): MirProgram {
            val block = MirEffectBlock(0, parameters, listOf(update, read), MirEffectTerminator.Return(MirValue.BlockLocal(2)))
            val entry = MirFunction("fixture.entry", parameters.map { it.type }, natural, listOf(block))
            return MirProgram(listOf(entry), listOf(MirNominalLayout(owner, listOf(field))))
        }

        program(read, update)
        assertFailsWith<IllegalArgumentException> { program(read.copy(index = replacement), update) }
        assertFailsWith<IllegalArgumentException> { program(read, update.copy(replacement = falseValue)) }
    }

    @Test fun anArrayFieldReadRetainsTheNominalTypeOfTheCallArgument() {
        val box = MirNominalType("fixture.Box")
        val cell = MirNominalType("fixture.Cell")
        val contents = MirEffectField(box, "contents", MirEffectType.Data(MirDataType("fixture.Array", MirArray(cell))))
        val value = MirEffectField(cell, "value", MirEffectType.Data(MirBuiltinScalars.naturalType))
        val parameters = listOf(MirEffectType.Nominal(box), MirEffectType.Data(MirBuiltinScalars.sizeType))
        val element = MirEffectBinding(2, MirEffectType.Nominal(cell))
        val result = MirEffectBinding(3, value.type)
        val read = MirEffectInstruction.ReadArrayField(element, contents, MirValue.BlockLocal(0), MirValue.BlockLocal(1))
        val call = MirEffectInstruction.Call(result, 1, listOf(MirValue.BlockLocal(element.slot)))
        val entry = MirEffectBlock(0, parameters.mapIndexed(::MirEffectBinding), listOf(read, call),
            MirEffectTerminator.Return(MirValue.BlockLocal(result.slot)))
        val body = MirEffectBlock(0, listOf(MirEffectBinding(0, element.type)),
            listOf(MirEffectInstruction.Read(MirEffectBinding(1, value.type), value, MirValue.BlockLocal(0))),
            MirEffectTerminator.Return(MirValue.BlockLocal(1)))
        val program = MirProgram(listOf(
            MirFunction("fixture.entry", parameters, MirBuiltinScalars.naturalType, listOf(entry)),
            MirFunction("fixture.read", listOf(element.type), MirBuiltinScalars.naturalType, listOf(body)),
        ), listOf(MirNominalLayout(box, listOf(contents)), MirNominalLayout(cell, listOf(value))))

        assertEquals(mapOf(0 to box, element.slot to cell), program.functions.first().nominalLocalTypes())
    }

    @Test fun anArmCanForwardItsOwnReplyButCannotUseItsSiblingsReply() {
        val bool = MirDataType("lym.core.Bool")
        val nat = MirDataType("lym.core.Nat")
        val owner = MirNominalType("fixture.Cell")
        val field = MirEffectField(owner, "value", MirEffectType.Data(nat))
        val layout = MirNominalLayout(owner, listOf(field))
        val condition = MirEffectBinding(0, MirEffectType.Data(bool))
        val initial = MirEffectBinding(1, MirEffectType.Data(nat))
        val cell = MirEffectBinding(2, MirEffectType.Nominal(owner))
        val trueReply = MirEffectBinding(3, MirEffectType.Data(nat))
        val falseReply = MirEffectBinding(4, MirEffectType.Data(nat))
        val joined = MirEffectBinding(5, MirEffectType.Data(nat))
        fun value(binding: MirEffectBinding) = MirValue.BlockLocal(binding.slot)

        val entry = MirEffectBlock(0, listOf(condition, initial),
            listOf(MirEffectInstruction.Allocate(cell, owner, listOf(value(initial)))),
            MirEffectTerminator.Branch(value(condition), 1, 2, 3))
        val whenTrue = MirEffectBlock(1, emptyList(), listOf(MirEffectInstruction.Read(trueReply, field, value(cell))),
            MirEffectTerminator.Jump(3, listOf(value(trueReply))))
        val join = MirEffectBlock(3, listOf(joined), emptyList(), MirEffectTerminator.Return(value(joined)))
        fun program(falseResult: MirEffectBinding): MirProgram {
            val whenFalse = MirEffectBlock(2, emptyList(), listOf(MirEffectInstruction.Read(falseReply, field, value(cell))),
                MirEffectTerminator.Jump(3, listOf(value(falseResult))))
            val function = MirFunction("fixture.entry", listOf(condition.type, initial.type), nat,
                listOf(entry, whenTrue, whenFalse, join))
            return MirProgram(listOf(function), listOf(layout))
        }

        program(falseReply)
        assertFailsWith<IllegalArgumentException> { program(trueReply) }
    }

    @Test fun loopTransfersUseOrderedCarriedTypesAndRespectRegionScope() {
        val nat = MirEffectType.Data(MirBuiltinScalars.naturalType)
        val bool = MirEffectType.Data(MirBuiltinScalars.booleanType)
        val header = listOf(MirEffectBinding(0, nat), MirEffectBinding(1, bool))
        val exit = listOf(MirEffectBinding(2, nat), MirEffectBinding(3, bool))
        val carried = header.map { MirValue.BlockLocal(it.slot) }
        val initial = listOf(MirValue.Natural(MirBuiltinScalars.naturalType, BigInteger.ONE), MirValue.Constructor(MirBuiltinScalars.booleanType, MirConstructor(MirBuiltinScalars.trueConstructor)))
        fun block(id: Int, end: MirEffectTerminator, parameters: List<MirEffectBinding> = emptyList()) =
            MirEffectBlock(id, parameters, emptyList(), end)
        fun program(back: MirEffectEdge, result: MirValue = MirValue.BlockLocal(exit[0].slot)): MirProgram {
            val blocks = listOf(
                block(0, MirEffectTerminator.Loop(MirEffectEdge(1, initial), exit = 4)),
                block(1, MirEffectTerminator.Branch(carried[1], 2, 3, join = null), header),
                block(2, MirEffectTerminator.Jump(back)),
                block(3, MirEffectTerminator.Jump(4, carried)),
                block(4, MirEffectTerminator.Return(result), exit),
            )
            return MirProgram(listOf(MirFunction("fixture.entry", emptyList(), nat.type, blocks)), emptyList())
        }

        val back = MirEffectEdge(1, listOf(carried[0], falseValue))
        program(back)
        assertFailsWith<IllegalArgumentException> { program(MirEffectEdge(1, back.arguments.reversed())) }
        assertFailsWith<IllegalArgumentException> { program(MirEffectEdge(3, emptyList())) }
        assertFailsWith<IllegalArgumentException> { program(back, result = carried[0]) }
    }

    @Test fun nestedCleanupProjectsStateToTheExactLoopBackAndExitDestinations() {
        val nat = MirBuiltinScalars.naturalType
        val state = MirEffectType.Data(nat)
        val guard = MirEffectType.Data(MirBuiltinScalars.booleanType)
        val parameters = listOf(state, guard)
        val literal = MirValue.Natural(nat, BigInteger.ONE)
        fun program(backTarget: Int = 5, backState: List<Int> = listOf(1), protectedBack: Int = 10):
            MirProgram {
            fun block(id: Int, end: MirEffectTerminator, vararg slots: Int): MirEffectBlock =
                MirEffectBlock(id, slots.map { MirEffectBinding(it, state) }, emptyList(), end)
            val outer = listOf(
                MirCleanupCapture(5, MirCleanupResume.Loop(CleanupLoopTransfer.BACK, 1, listOf(1))),
                MirCleanupCapture(6, MirCleanupResume.Loop(CleanupLoopTransfer.EXIT, 2, listOf(1))),
            )
            val inner = listOf(
                MirCleanupCapture(10, MirCleanupResume.Loop(CleanupLoopTransfer.BACK, backTarget, backState)),
                MirCleanupCapture(11, MirCleanupResume.Loop(CleanupLoopTransfer.EXIT, 6, listOf(1))),
            )
            val blocks = listOf(
                MirEffectBlock(0, parameters.mapIndexed(::MirEffectBinding), emptyList(),
                    MirEffectTerminator.Loop(MirEffectEdge(1, listOf(MirValue.BlockLocal(0))), exit = 2)),
                block(1, MirEffectTerminator.Cleanup(3, 4, outer, 7, stateful = true), 2),
                block(2, MirEffectTerminator.Return(MirValue.BlockLocal(3)), 3),
                block(3, MirEffectTerminator.Cleanup(8, 9, inner, 12, stateful = true)),
                block(4, MirEffectTerminator.Jump(7, listOf(literal, MirValue.BlockLocal(4))), 4),
                block(5, MirEffectTerminator.CleanupExit(1), 5),
                block(6, MirEffectTerminator.CleanupExit(1), 6),
                block(7, MirEffectTerminator.CleanupExit(1), 7, 8),
                block(8, MirEffectTerminator.Branch(MirValue.BlockLocal(1), 13, 14, join = null)),
                block(9, MirEffectTerminator.Jump(12, listOf(literal, MirValue.BlockLocal(9))), 9),
                block(10, MirEffectTerminator.CleanupExit(3), 10),
                block(11, MirEffectTerminator.CleanupExit(3), 11),
                block(12, MirEffectTerminator.CleanupExit(3), 12, 13),
                block(13, MirEffectTerminator.Jump(protectedBack, listOf(MirValue.BlockLocal(2)))),
                block(14, MirEffectTerminator.Jump(11, listOf(MirValue.BlockLocal(2)))),
            )
            return MirProgram(listOf(MirFunction("fixture.entry", parameters, nat, blocks)))
        }

        program()
        assertContains(assertFailsWith<IllegalArgumentException> { program(backTarget = 6) }.message.orEmpty(),
            "wrong loop back successor")
        assertContains(assertFailsWith<IllegalArgumentException> { program(backState = listOf(0)) }.message.orEmpty(),
            "loop back selects invalid completion state slots")
        assertContains(assertFailsWith<IllegalArgumentException> { program(protectedBack = 5) }.message.orEmpty(),
            "jump targets neither its join nor its active loop")
        assertContains(assertFailsWith<IllegalArgumentException> { program(protectedBack = 11) }.message.orEmpty(),
            "cleanup exit has no incoming edge")
    }

    @Test fun aReturnInsideTheLoopResumesThroughCleanupAndKeepsLoopEdgesSeparate() {
        val nat = MirBuiltinScalars.naturalType
        val bool = MirEffectType.Data(MirBuiltinScalars.booleanType)
        val state = MirEffectType.Data(nat)
        val inputs = listOf(bool, bool, state)
        val current = MirValue.BlockLocal(3)

        fun program(returnTarget: Int?, exitState: MirValue = current): MirProgram {
            fun block(id: Int, end: MirEffectTerminator, vararg parameters: MirEffectBinding) =
                MirEffectBlock(id, parameters.toList(), emptyList(), end)
            val captures = listOf(
                MirCleanupCapture(10, MirCleanupResume.Next(11)),
                MirCleanupCapture(12, MirCleanupResume.Return(null)),
            )
            val nested = listOf(MirCleanupCapture(14, MirCleanupResume.Return(returnTarget)))
            val blocks = listOf(
                block(0, MirEffectTerminator.Cleanup(1, 2, captures, 13), *inputs.mapIndexed(::MirEffectBinding).toTypedArray()),
                block(1, MirEffectTerminator.Loop(MirEffectEdge(3, listOf(MirValue.BlockLocal(2))), exit = 4)),
                block(2, MirEffectTerminator.Jump(13, emptyList())),
                block(3, MirEffectTerminator.Branch(MirValue.BlockLocal(0), 5, 6, null), MirEffectBinding(3, state)),
                block(4, MirEffectTerminator.Jump(10, listOf(MirValue.BlockLocal(4))), MirEffectBinding(4, state)),
                block(5, MirEffectTerminator.Cleanup(7, 8, nested, 15)),
                block(6, MirEffectTerminator.Branch(MirValue.BlockLocal(1), 9, 16, null)),
                block(7, MirEffectTerminator.Jump(14, listOf(current))),
                block(8, MirEffectTerminator.Jump(15, emptyList())),
                block(9, MirEffectTerminator.Jump(3, listOf(MirValue.Natural(nat, BigInteger.ZERO)))),
                block(10, MirEffectTerminator.CleanupExit(0), MirEffectBinding(5, state)),
                block(11, MirEffectTerminator.Return(MirValue.BlockLocal(6)), MirEffectBinding(6, state)),
                block(12, MirEffectTerminator.CleanupExit(0), MirEffectBinding(7, state)),
                block(13, MirEffectTerminator.CleanupExit(0)),
                block(14, MirEffectTerminator.CleanupExit(5), MirEffectBinding(8, state)),
                block(15, MirEffectTerminator.CleanupExit(5)),
                block(16, MirEffectTerminator.Jump(4, listOf(exitState))),
            )
            return MirProgram(listOf(MirFunction("fixture.entry", inputs, nat, blocks)))
        }

        program(12)
        for (wrongTarget in listOf(3, 4, null)) {
            assertContains(assertFailsWith<IllegalArgumentException> { program(wrongTarget) }.message.orEmpty(),
                "wrong function return successor")
        }
        assertContains(assertFailsWith<IllegalArgumentException> { program(12, exitState = falseValue) }.message.orEmpty(),
            "edge arguments do not match the block parameters")
    }

    @Test fun anImmutableRecordKeepsTheTypesOfItsOrderedFields() {
        val pair = MirDataType("lym.core.Pair", MirRecord(MirConstructor("lym.core.Pair.intro", listOf(
            MirDataType("lym.core.Nat"), MirDataType("lym.core.Bool"),
        ))))
        val natural = MirValue.Natural(MirBuiltinScalars.naturalType, BigInteger.ONE)
        val boolean = falseValue
        fun program(fields: List<MirValue>): MirProgram {
            val result = MirValue.ConstructRecord(pair, fields)
            val entry = MirEffectBlock(0, emptyList(), emptyList(), MirEffectTerminator.Return(result))
            val function = MirFunction("fixture.entry", emptyList(), pair, listOf(entry))
            return MirProgram(listOf(function), emptyList())
        }

        program(listOf(natural, boolean))
        assertFailsWith<IllegalArgumentException> { program(listOf(boolean, natural)) }
        assertFailsWith<IllegalArgumentException> { program(listOf(natural)) }
    }

    @Test fun aNaturalSuccessorNeedsANaturalOperand() {
        val nat = MirBuiltinScalars.naturalType
        val inputs = listOf(MirEffectType.Data(nat), MirEffectType.Data(MirBuiltinScalars.booleanType))
        fun program(operand: MirValue, predecessor: MirDataType = nat): MirProgram {
            val successor = MirConstructor(MirBuiltinScalars.successorConstructor, listOf(predecessor))
            val result = MirValue.Constructor(nat, successor, listOf(operand))
            val entry = MirEffectBlock(0, inputs.mapIndexed(::MirEffectBinding), emptyList(), MirEffectTerminator.Return(result))
            return MirProgram(listOf(MirFunction("fixture.entry", inputs, nat, listOf(entry))), emptyList())
        }

        program(MirValue.BlockLocal(0))
        assertFailsWith<IllegalArgumentException> { program(MirValue.BlockLocal(1)) }
        assertFailsWith<IllegalArgumentException> { program(MirValue.BlockLocal(1), MirBuiltinScalars.booleanType) }
        assertContains(assertFailsWith<IllegalArgumentException> { program(MirValue.Local(0)) }.message.orEmpty(),
            "effect MIR cannot use a lexical local as a block slot")
    }

    @Test fun aVariantTagTestNeedsItsSubjectsExactLayoutAndADeclaredConstructor() {
        val yes = MirVariantConstructor("fixture.Decision.yes", emptyList())
        val no = MirVariantConstructor("fixture.Decision.no", emptyList())
        val decision = MirDataType("fixture.Decision", MirVariant(listOf(yes, no)))
        val input = MirEffectBinding(0, MirEffectType.Data(decision))
        fun program(type: MirDataType, constructor: String): MirProgram {
            val result = MirValue.IsVariant(type, MirValue.BlockLocal(input.slot), constructor)
            val block = MirEffectBlock(0, listOf(input), emptyList(), MirEffectTerminator.Return(result))
            val function = MirFunction("fixture.entry", listOf(input.type), MirBuiltinScalars.booleanType, listOf(block))
            return MirProgram(listOf(function), emptyList())
        }

        program(decision, yes.name)
        assertFailsWith<IllegalArgumentException> { program(decision, "fixture.Decision.other") }
        val swapped = decision.copy(shape = MirVariant(listOf(no, yes)))
        assertFailsWith<IllegalArgumentException> { program(swapped, yes.name) }
    }

    @Test fun aDirectCallTakesTheCalleesOrderedNominalAndDataParameters() {
        val nat = MirDataType("lym.core.Nat")
        val owner = MirNominalType("fixture.Cell")
        val field = MirEffectField(owner, "value", MirEffectType.Data(nat))
        val layout = MirNominalLayout(owner, listOf(field))
        val data = MirEffectType.Data(nat)
        val nominal = MirEffectType.Nominal(owner)
        val initial = MirEffectBinding(0, data)
        val cell = MirEffectBinding(1, nominal)
        val observation = MirEffectBinding(2, data)
        val receiver = MirEffectBinding(0, nominal)
        val update = MirEffectBinding(1, data)
        val reply = MirEffectBinding(2, data)
        fun value(binding: MirEffectBinding) = MirValue.BlockLocal(binding.slot)

        val changes = listOf(MirEffectInstruction.Write(field, value(receiver), value(update)),
            MirEffectInstruction.Read(reply, field, value(receiver)))
        val implementation = MirEffectBlock(0, listOf(receiver, update), changes, MirEffectTerminator.Return(value(reply)))
        val callee = MirFunction("fixture.update", listOf(nominal, data), nat, listOf(implementation))
        fun program(arguments: List<MirValue>): MirProgram {
            val instructions = listOf(MirEffectInstruction.Allocate(cell, owner, listOf(value(initial))),
                MirEffectInstruction.Call(observation, 1, arguments))
            val entry = MirEffectBlock(0, listOf(initial), instructions, MirEffectTerminator.Return(value(observation)))
            val main = MirFunction("fixture.entry", listOf(data), nat, listOf(entry))
            return MirProgram(listOf(main, callee), listOf(layout))
        }

        program(listOf(value(cell), value(initial)))
        assertFailsWith<IllegalArgumentException> { program(listOf(value(initial), value(cell))) }
    }

    @Test fun directRecursionKeepsItsReachableWorkersAndTypedCallSlots() {
        val natural = MirBuiltinScalars.naturalType
        val data = MirEffectType.Data(natural)
        fun worker(name: String, targets: List<Int>, operand: MirValue = MirValue.BlockLocal(0)): MirFunction {
            val calls = targets.mapIndexed { index, target ->
                MirEffectInstruction.Call(MirEffectBinding(index + 1, data), target, listOf(operand))
            }
            val body = MirEffectBlock(0, listOf(MirEffectBinding(0, data)), calls,
                MirEffectTerminator.Return(MirValue.BlockLocal(calls.size)))
            return MirFunction(name, listOf(data), natural, listOf(body))
        }

        val entry = worker("fixture.entry", listOf(1))
        val peer = worker("fixture.peer", listOf(0, 2))
        val helper = worker("fixture.helper", emptyList())
        val mutual = MirProgram(listOf(entry, peer, helper))
        assertEquals(listOf(0, 1, 2), mutual.reachableFrom(listOf(0)))
        assertEquals(listOf(0, 1), mutual.reachableFrom(listOf(0), external = setOf(1)))

        val self = worker("fixture.entry", listOf(0))
        assertEquals(listOf(0), MirProgram(listOf(self)).reachableFrom(listOf(0)))
        val detached = listOf(worker("fixture.first", listOf(2)), worker("fixture.second", listOf(1)))
        assertContains(assertFailsWith<IllegalArgumentException> { MirProgram(listOf(self) + detached) }
            .message.orEmpty(), "unreachable function")
        val wronglyTyped = worker(entry.name, listOf(1), falseValue)
        assertContains(assertFailsWith<IllegalArgumentException> { MirProgram(listOf(wronglyTyped, peer, helper)) }
            .message.orEmpty(), "arguments do not match the target signature")
        val missing = worker(peer.name, listOf(3))
        assertContains(assertFailsWith<IllegalArgumentException> { MirProgram(listOf(entry, missing, helper)) }
            .message.orEmpty(), "call target '3' is unavailable")
        val ambiguous = worker(entry.name, listOf(0, 2))
        assertContains(assertFailsWith<IllegalArgumentException> { MirProgram(listOf(entry, ambiguous, helper)) }
            .message.orEmpty(), "duplicate effect MIR function")
    }

    @Test fun aProtectedRaiseUsesTheNearestTypedHandler() {
        val nat = MirDataType("lym.core.Nat")
        val owner = MirNominalType("fixture.Signal")
        val layout = MirNominalLayout(owner, emptyList(), exceptionMessage = MirExceptionMessage.Constant("caught"))
        val issue = MirEffectBinding(0, MirEffectType.Nominal(owner))
        val caught = MirEffectBinding(1, MirEffectType.Nominal(owner))
        val joined = MirEffectBinding(2, MirEffectType.Data(nat))
        val entry = MirEffectBlock(0, emptyList(), listOf(MirEffectInstruction.Allocate(issue, owner, emptyList())),
            MirEffectTerminator.Handle(1, 2, 3, owner))
        val handler = MirEffectBlock(2, listOf(caught), emptyList(),
            MirEffectTerminator.Jump(3, listOf(MirValue.Natural(MirBuiltinScalars.naturalType, BigInteger.ONE))))
        val join = MirEffectBlock(3, listOf(joined), emptyList(), MirEffectTerminator.Return(MirValue.BlockLocal(joined.slot)))
        fun program(target: Int?, mayEscape: Boolean = false): MirProgram {
            val exceptional = target?.let { MirEffectEdge(it, emptyList()) }
            val raising = MirEffectBlock(1, emptyList(), emptyList(), MirEffectTerminator.Raise(MirValue.BlockLocal(issue.slot), exceptional))
            val function = MirFunction("fixture.caught", emptyList(), nat, listOf(entry, raising, handler, join), owner,
                mayEscape = mayEscape)
            val reply = MirEffectBinding(0, MirEffectType.Data(nat))
            val call = MirEffectInstruction.Call(reply, 1, emptyList())
            val caller = MirFunction("fixture.entry", emptyList(), nat, listOf(MirEffectBlock(0, emptyList(), listOf(call),
                MirEffectTerminator.Return(MirValue.BlockLocal(reply.slot)))))
            return MirProgram(listOf(caller, function), listOf(layout))
        }

        program(2)
        assertFailsWith<IllegalArgumentException> { program(null) }
        assertFailsWith<IllegalArgumentException> { program(3) }
        assertContains(assertFailsWith<IllegalArgumentException> { program(2, mayEscape = true) }.message.orEmpty(),
            "call changes the exception carrier")
    }

    @Test fun aTerminalHandlerRetainsTheEnclosingNormalAndExceptionalExits() {
        val nat = MirBuiltinScalars.naturalType
        val owner = MirNominalType("fixture.Signal")
        val layout = MirNominalLayout(owner, emptyList(), exceptionMessage = MirExceptionMessage.Constant("caught"))
        val carrier = MirEffectType.Nominal(owner)
        val issue = MirEffectBinding(0, carrier)
        val caught = MirEffectBinding(1, carrier)
        val outerCaught = MirEffectBinding(2, carrier)
        val joined = MirEffectBinding(3, MirEffectType.Data(nat))
        val normal = MirEffectTerminator.Jump(5, listOf(MirValue.Natural(nat, BigInteger.ONE)))
        fun raise(issue: MirEffectBinding, target: Int) =
            MirEffectTerminator.Raise(MirValue.BlockLocal(issue.slot), MirEffectEdge(target, emptyList()))

        fun program(
            recovery: MirEffectTerminator,
            protectedParameters: List<MirEffectBinding> = emptyList(),
            handlerParameters: List<MirEffectBinding> = listOf(caught),
        ): MirProgram {
            val blocks = listOf(
                MirEffectBlock(0, listOf(issue), emptyList(), MirEffectTerminator.Handle(1, 4, 5, owner)),
                MirEffectBlock(1, emptyList(), emptyList(), MirEffectTerminator.Handle(2, 3, null, owner)),
                MirEffectBlock(2, protectedParameters, emptyList(), raise(issue, 3)),
                MirEffectBlock(3, handlerParameters, emptyList(), recovery),
                MirEffectBlock(4, listOf(outerCaught), emptyList(), normal),
                MirEffectBlock(5, listOf(joined), emptyList(), MirEffectTerminator.Return(MirValue.BlockLocal(joined.slot))),
            )
            return MirProgram(listOf(MirFunction("fixture.entry", listOf(carrier), nat, blocks, owner)), listOf(layout))
        }

        program(normal)
        program(raise(caught, 4))
        assertContains(assertFailsWith<IllegalArgumentException> {
            program(raise(caught, 3))
        }.message.orEmpty(), "wrong exceptional successor")
        assertContains(assertFailsWith<IllegalArgumentException> {
            program(normal, protectedParameters = listOf(MirEffectBinding(4, carrier)))
        }.message.orEmpty(), "protected block takes no parameters")
        assertContains(assertFailsWith<IllegalArgumentException> {
            program(normal, handlerParameters = listOf(caught.copy(type = MirEffectType.Data(nat))))
        }.message.orEmpty(), "handler needs the exact exception carrier as its first parameter")
    }

    @Test fun cleanupUsesOwnedTypedPortsWithoutExposingTheirValuesToCleanup() {
        val nat = MirBuiltinScalars.naturalType
        val owner = MirNominalType("fixture.Signal")
        val layout = MirNominalLayout(owner, emptyList(), exceptionMessage = MirExceptionMessage.Constant("caught"))
        val guard = MirEffectBinding(0, MirEffectType.Data(MirBuiltinScalars.booleanType))
        val issue = MirEffectBinding(1, MirEffectType.Nominal(owner))
        val returned = MirEffectBinding(2, MirEffectType.Data(nat))
        val caught = issue.copy(slot = 3)
        val joined = returned.copy(slot = 4)
        val value = MirValue.Natural(nat, BigInteger.ONE)
        val propagated = MirEffectTerminator.Raise(MirValue.BlockLocal(issue.slot), null)

        fun program(
            protectedTarget: Int? = 4, cleanupEnd: MirEffectTerminator = MirEffectTerminator.Jump(5, emptyList()),
            terminal: Boolean = false, portOwner: Int = 0,
            captures: (List<MirCleanupCapture>) -> List<MirCleanupCapture> = { it },
        ): MirProgram {
            fun block(id: Int, end: MirEffectTerminator, parameters: List<MirEffectBinding> = emptyList()) =
                MirEffectBlock(id, parameters, emptyList(), end)
            val cleaned = 5.takeUnless { terminal }
            val join = 6.takeUnless { terminal }
            val capturesInOrder = listOf(
                MirCleanupCapture(3, MirCleanupResume.Next(join)),
                MirCleanupCapture(4, MirCleanupResume.Raise(null)),
            )
            val blocks = mutableListOf(
                block(0, MirEffectTerminator.Cleanup(1, 2, captures(capturesInOrder), cleaned), listOf(guard, issue)),
                block(1, MirEffectTerminator.Branch(MirValue.BlockLocal(guard.slot), 7, 8, null)),
                block(2, cleanupEnd),
                block(3, MirEffectTerminator.CleanupExit(portOwner), listOf(returned)),
                block(4, MirEffectTerminator.CleanupExit(0), listOf(caught)),
                block(7, MirEffectTerminator.Jump(3, listOf(value))),
                block(8, propagated.copy(exceptional = protectedTarget?.let { MirEffectEdge(it, emptyList()) })),
            )
            if (cleaned != null && join != null) {
                blocks += block(cleaned, MirEffectTerminator.CleanupExit(0))
                blocks += block(join, MirEffectTerminator.Return(MirValue.BlockLocal(joined.slot)), listOf(joined))
            }
            return MirProgram(listOf(MirFunction("fixture.entry", listOf(guard.type, issue.type), nat, blocks, owner)),
                listOf(layout))
        }

        program()
        program(cleanupEnd = propagated, terminal = true)
        program(cleanupEnd = MirEffectTerminator.Return(value), terminal = true)
        assertContains(assertFailsWith<IllegalArgumentException> { program(captures = { it.reversed() }) }.message.orEmpty(),
            "normal, function return, loop back, loop exit and exceptional order")
        assertContains(assertFailsWith<IllegalArgumentException> {
            program(captures = { it + it.last().copy(port = 7) })
        }.message.orEmpty(), "with unique roles")
        assertContains(assertFailsWith<IllegalArgumentException> {
            program(captures = { it.dropLast(1) })
        }.message.orEmpty(), "wrong exceptional successor or carrier")
        assertContains(assertFailsWith<IllegalArgumentException> {
            program(captures = { it.drop(1) })
        }.message.orEmpty(), "jump targets neither its join nor its active loop")
        assertContains(assertFailsWith<IllegalArgumentException> {
            program(captures = { listOf(it.first(), it.last().copy(resume = MirCleanupResume.Raise(4))) })
        }.message.orEmpty(), "wrong exceptional successor or carrier")
        assertContains(assertFailsWith<IllegalArgumentException> {
            program(captures = { listOf(it.first().copy(resume = MirCleanupResume.Next(null)), it.last()) })
        }.message.orEmpty(), "changes the restored normal result")
        assertContains(assertFailsWith<IllegalArgumentException> { program(portOwner = 1) }.message.orEmpty(),
            "empty port of its owner")
        assertContains(assertFailsWith<IllegalArgumentException> { program(protectedTarget = 5) }.message.orEmpty(),
            "wrong exceptional successor")
        assertContains(assertFailsWith<IllegalArgumentException> {
            program(cleanupEnd = propagated.copy(exceptional = MirEffectEdge(4, emptyList())), terminal = true)
        }.message.orEmpty(), "wrong exceptional successor")
        assertContains(assertFailsWith<IllegalArgumentException> {
            program(cleanupEnd = propagated.copy(value = MirValue.BlockLocal(caught.slot)), terminal = true)
        }.message.orEmpty(), "operand is outside its definition")
    }

    @Test fun nestedCleanupResumesOnlyAtTheOuterFunctionReturnCapture() {
        val nat = MirBuiltinScalars.naturalType
        val guard = MirEffectBinding(0, MirEffectType.Data(MirBuiltinScalars.booleanType))
        val value = MirValue.Natural(nat, BigInteger.ONE)
        val returns = MirEffectType.Data(nat)

        fun program(nestedReturnTarget: Int?, nestedExit: MirEffectTerminator = MirEffectTerminator.Jump(11, listOf(value))):
            MirProgram {
            fun block(id: Int, end: MirEffectTerminator, parameters: List<MirEffectBinding> = emptyList()) =
                MirEffectBlock(id, parameters, emptyList(), end)
            val captures = listOf(
                MirCleanupCapture(3, MirCleanupResume.Next(13)),
                MirCleanupCapture(4, MirCleanupResume.Return(null)),
            )
            val nested = listOf(MirCleanupCapture(11, MirCleanupResume.Return(nestedReturnTarget)))
            val blocks = listOf(
                block(0, MirEffectTerminator.Cleanup(1, 2, captures, 5), listOf(guard)),
                block(1, MirEffectTerminator.Branch(MirValue.BlockLocal(guard.slot), 6, 7, 8)),
                block(2, MirEffectTerminator.Jump(5, emptyList())),
                block(3, MirEffectTerminator.CleanupExit(0), listOf(MirEffectBinding(1, returns))),
                block(4, MirEffectTerminator.CleanupExit(0), listOf(MirEffectBinding(2, returns))),
                block(5, MirEffectTerminator.CleanupExit(0)),
                block(6, MirEffectTerminator.Cleanup(9, 10, nested, 12)),
                block(7, MirEffectTerminator.Jump(8, listOf(value))),
                block(8, MirEffectTerminator.Jump(3, listOf(MirValue.BlockLocal(3))), listOf(MirEffectBinding(3, returns))),
                block(9, nestedExit),
                block(10, MirEffectTerminator.Jump(12, emptyList())),
                block(11, MirEffectTerminator.CleanupExit(6), listOf(MirEffectBinding(4, returns))),
                block(12, MirEffectTerminator.CleanupExit(6)),
                block(13, MirEffectTerminator.Return(MirValue.BlockLocal(5)), listOf(MirEffectBinding(5, returns))),
            )
            return MirProgram(listOf(MirFunction("fixture.entry", listOf(guard.type), nat, blocks)))
        }

        program(4)
        for (wrongTarget in listOf(3, 8, null)) {
            assertContains(assertFailsWith<IllegalArgumentException> { program(wrongTarget) }.message.orEmpty(),
                "wrong function return successor")
        }
        assertContains(assertFailsWith<IllegalArgumentException> {
            program(4, MirEffectTerminator.Return(value))
        }.message.orEmpty(), "return bypasses its cleanup capture")
    }

    @Test fun aRestoredReturnCanSelectCompletionStateButCannotSelectTheCleanupReply() {
        val nat = MirBuiltinScalars.naturalType
        val state = MirEffectType.Data(nat)
        val literal = MirValue.Natural(nat, BigInteger.ONE)
        val error = MirNominalType("fixture.Failure")
        fun program(projection: List<Int>): MirProgram {
            fun block(id: Int, end: MirEffectTerminator, vararg slots: Int): MirEffectBlock =
                MirEffectBlock(id, slots.map { MirEffectBinding(it, state) }, emptyList(), end)
            val outer = MirCleanupCapture(3, MirCleanupResume.Return(null))
            val inner = MirCleanupCapture(7, MirCleanupResume.Return(3, projection))
            val blocks = listOf(
                block(0, MirEffectTerminator.Cleanup(1, 2, listOf(outer), 4, stateful = true)),
                block(1, MirEffectTerminator.Cleanup(5, 6, listOf(inner), 8, stateful = true)),
                block(2, MirEffectTerminator.Jump(4, listOf(MirValue.BlockLocal(0))), 0),
                block(3, MirEffectTerminator.CleanupExit(0), 1, 2),
                block(4, MirEffectTerminator.CleanupExit(0), 3),
                block(5, MirEffectTerminator.Jump(7, listOf(literal, literal, literal))),
                block(6, MirEffectTerminator.Jump(8, listOf(literal, MirValue.BlockLocal(4), MirValue.BlockLocal(5))), 4, 5),
                block(7, MirEffectTerminator.CleanupExit(1), 6, 7, 8),
                block(8, MirEffectTerminator.CleanupExit(1), 9, 10, 11),
            )
            val entry = MirFunction("fixture.entry", emptyList(), nat, blocks, exceptionType = error)
            return MirProgram(listOf(entry), listOf(MirNominalLayout(error, emptyList(),
                exceptionMessage = MirExceptionMessage.Constant("failure"))))
        }

        program(listOf(2))
        assertContains(assertFailsWith<IllegalArgumentException> { program(listOf(0)) }.message.orEmpty(),
            "selects invalid completion state slots")
        assertContains(assertFailsWith<IllegalArgumentException> { program(emptyList()) }.message.orEmpty(),
            "state does not match the outer capture")
    }

    @Test fun aFailedCallUsesDefinedStateAndCleanupTransfersOnlyItsCompletedStateToTheHandler() {
        val nat = MirBuiltinScalars.naturalType
        val state = MirEffectType.Data(nat)
        val error = MirNominalType("fixture.Failure")
        val failure = MirEffectType.Nominal(error)
        val literal = MirValue.Natural(nat, BigInteger.ONE)
        val issue = MirEffectBinding(0, failure)
        val before = MirEffectBinding(1, state)
        val reply = MirEffectBinding(2, state)
        fun program(
            snapshot: MirValue.BlockLocal = MirValue.BlockLocal(before.slot), projection: List<Int> = listOf(1), capture: Boolean = true,
        ): MirProgram {
            val captures = if (capture) listOf(MirCleanupCapture(5, MirCleanupResume.Raise(2, projection))) else emptyList()
            val prefix = listOf(
                MirEffectInstruction.Bind(before, literal),
                MirEffectInstruction.Call(reply, 1, listOf(MirValue.BlockLocal(issue.slot)),
                    if (capture) MirEffectEdge(5, listOf(snapshot)) else null),
            )
            val blocks = buildList {
                add(MirEffectBlock(0, listOf(issue), emptyList(), MirEffectTerminator.Handle(1, 2, null, error)))
                add(MirEffectBlock(1, emptyList(), emptyList(), MirEffectTerminator.Cleanup(3, 4, captures, 6, stateful = true)))
                add(MirEffectBlock(2, listOf(MirEffectBinding(3, failure), MirEffectBinding(4, state)), emptyList(),
                    MirEffectTerminator.Return(MirValue.BlockLocal(4))))
                add(MirEffectBlock(3, emptyList(), prefix, MirEffectTerminator.Raise(MirValue.BlockLocal(issue.slot),
                    if (capture) MirEffectEdge(5, listOf(MirValue.BlockLocal(reply.slot))) else null)))
                add(MirEffectBlock(4, listOf(MirEffectBinding(5, state)), emptyList(),
                    MirEffectTerminator.Jump(6, listOf(literal, MirValue.BlockLocal(5)))))
                if (capture) add(MirEffectBlock(5, listOf(MirEffectBinding(6, failure), MirEffectBinding(7, state)), emptyList(),
                    MirEffectTerminator.CleanupExit(1)))
                add(MirEffectBlock(6, listOf(MirEffectBinding(8, state), MirEffectBinding(9, state)), emptyList(),
                    MirEffectTerminator.CleanupExit(1)))
            }
            val entry = MirFunction("fixture.entry", listOf(failure), nat, blocks, error)
            val callee = MirFunction("fixture.fail", listOf(failure), nat,
                listOf(MirEffectBlock(0, listOf(issue), emptyList(), MirEffectTerminator.Raise(MirValue.BlockLocal(0), null))), error)
            return MirProgram(listOf(entry, callee), listOf(MirNominalLayout(error, emptyList(),
                exceptionMessage = MirExceptionMessage.Constant("failure"))))
        }

        program()
        assertContains(assertFailsWith<IllegalArgumentException> { program(snapshot = MirValue.BlockLocal(reply.slot)) }.message.orEmpty(),
            "operand is outside its definition")
        assertContains(assertFailsWith<IllegalArgumentException> { program(snapshot = MirValue.BlockLocal(issue.slot)) }.message.orEmpty(),
            "edge arguments do not match the block parameters")
        assertContains(assertFailsWith<IllegalArgumentException> { program(projection = listOf(0)) }.message.orEmpty(),
            "exception selects invalid completion state slots")
        assertContains(assertFailsWith<IllegalArgumentException> { program(capture = false) }.message.orEmpty(),
            "protected exception bypasses cleanup capture")
    }

    @Test fun onlyAUnitCallHasNoRuntimeReplySlot() {
        val nat = MirDataType("lym.core.Nat")
        val reply = MirEffectBinding(0, MirEffectType.Data(nat))
        val constant = MirEffectTerminator.Return(MirValue.Natural(MirBuiltinScalars.naturalType, BigInteger.ONE))
        fun worker(name: String, result: MirDataType, exit: MirEffectTerminator): MirFunction =
            MirFunction(name, emptyList(), result, listOf(MirEffectBlock(0, emptyList(), emptyList(), exit)))
        val unitWorker = worker("fixture.unitWorker", effectUnitType, MirEffectTerminator.ReturnUnit)
        val natWorker = worker("fixture.natWorker", nat, constant)
        val abstract = MirTypeParameter(0)
        val identity = MirFunction("fixture.identity", listOf(abstract), abstract, MirValue.Parameter(0))
        val unit = MirValue.Constructor(effectUnitType, MirConstructor(MirBuiltinScalars.unitConstructor))
        val useUnit = MirEffectInstruction.Evaluate(MirValue.Call(3, listOf(unit), mapOf(0 to effectUnitType)))
        fun program(unitResult: MirEffectBinding?, natResult: MirEffectBinding?): MirProgram {
            val calls = listOf(MirEffectInstruction.Call(unitResult, 1, emptyList()),
                MirEffectInstruction.Call(natResult, 2, emptyList()), useUnit)
            val entry = MirEffectBlock(0, emptyList(), calls, constant)
            val main = MirFunction("fixture.entry", emptyList(), nat, listOf(entry))
            return MirProgram(listOf(main, unitWorker, natWorker, identity), emptyList())
        }

        program(null, reply)
        assertFailsWith<IllegalArgumentException> { program(reply, reply.copy(slot = 1)) }
        assertFailsWith<IllegalArgumentException> { program(null, null) }
    }

    @Test fun effectCallsShareAnOpenTargetAndCheckTheInstantiatedReply() {
        val abstract = MirTypeParameter(2)
        val nat = MirBuiltinScalars.naturalType
        val bool = MirBuiltinScalars.booleanType
        val cell = MirNominalType("fixture.Cell")
        val field = MirEffectField(cell, "value", MirEffectType.Data(nat))
        val layout = MirNominalLayout(cell, listOf(field))
        val stored = MirValue.Natural(nat, BigInteger.ONE)
        val unit = MirValue.Constructor(effectUnitType, MirConstructor(MirBuiltinScalars.unitConstructor))
        val cellType = MirEffectType.Nominal(cell)
        val openParameters = listOf(cellType, MirEffectType.TypeParameter(abstract))
        val receiver = MirValue.BlockLocal(0)
        val worker = MirFunction("fixture.writeAndKeep", openParameters, abstract, listOf(
            MirEffectBlock(0, openParameters.mapIndexed(::MirEffectBinding), listOf(MirEffectInstruction.Write(field, receiver, stored)),
                MirEffectTerminator.Return(MirValue.BlockLocal(1))),
        ))
        val reply = MirEffectBinding(1, MirEffectType.Data(bool))
        fun program(arguments: Map<Int, MirResultType>, unitSlot: MirEffectBinding? = null): MirProgram {
            val calls = listOf(
                MirEffectInstruction.Call(reply, 1, listOf(receiver, falseValue), typeArguments = arguments),
                MirEffectInstruction.Call(unitSlot, 1, listOf(receiver, unit), typeArguments = mapOf(2 to effectUnitType)),
            )
            val main = MirFunction("fixture.entry", listOf(cellType), bool, listOf(
                MirEffectBlock(0, listOf(MirEffectBinding(0, cellType)), calls, MirEffectTerminator.Return(MirValue.BlockLocal(1))),
            ))
            return MirProgram(listOf(main, worker), listOf(layout))
        }

        program(mapOf(2 to bool))
        assertFailsWith<IllegalArgumentException> { program(mapOf(0 to bool)) }
        assertFailsWith<IllegalArgumentException> { program(mapOf(2 to nat)) }
        assertFailsWith<IllegalArgumentException> { program(mapOf(2 to bool), MirEffectBinding(2, MirEffectType.Data(effectUnitType))) }
    }

    @Test fun aReferenceFieldReplyProvidesTheTypedReceiverOfTheNextOperation() {
        val nat = MirDataType("lym.core.Nat")
        val cell = MirEffectType.Nominal(MirNominalType("fixture.Cell"))
        val head = MirEffectType.Nominal(MirNominalType("fixture.Head"))
        val value = MirEffectField(cell.nominal, "value", MirEffectType.Data(nat))
        val next = MirEffectField(head.nominal, "next", cell)
        val layouts = listOf(MirNominalLayout(cell.nominal, listOf(value)), MirNominalLayout(head.nominal, listOf(next)))
        val literal = MirValue.Natural(MirBuiltinScalars.naturalType, BigInteger.ONE)
        fun program(replyType: MirEffectType): MirProgram {
            val instructions = listOf(
                MirEffectInstruction.Allocate(MirEffectBinding(0, cell), cell.nominal, listOf(literal)),
                MirEffectInstruction.Allocate(MirEffectBinding(1, head), head.nominal, listOf(MirValue.BlockLocal(0))),
                MirEffectInstruction.Read(MirEffectBinding(2, replyType), next, MirValue.BlockLocal(1)),
                MirEffectInstruction.Write(value, MirValue.BlockLocal(2), literal),
            )
            val entry = MirEffectBlock(0, emptyList(), instructions, MirEffectTerminator.Return(literal))
            return MirProgram(listOf(MirFunction("fixture.entry", emptyList(), nat, listOf(entry))), layouts)
        }

        program(cell)
        assertFailsWith<IllegalArgumentException> { program(head) }
    }
}
