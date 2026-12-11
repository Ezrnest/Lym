package lymc.backend.jvm.kotlin

import java.math.BigInteger
import kotlin.test.Test
import kotlin.test.assertEquals
import lymc.backend.jvm.ir.JvmCleanupCapture
import lymc.backend.jvm.ir.JvmCleanupFailureMode
import lymc.backend.jvm.ir.JvmCleanupResume
import lymc.backend.jvm.ir.JvmCleanupSuccessLayout
import lymc.backend.jvm.ir.JvmCleanupTag
import lymc.backend.jvm.ir.JvmEffectBinding
import lymc.backend.jvm.ir.JvmEffectBlock
import lymc.backend.jvm.ir.JvmEffectEdge
import lymc.backend.jvm.ir.JvmEffectInstruction
import lymc.backend.jvm.ir.JvmEffectTerminator
import lymc.backend.jvm.ir.JvmEffectType
import lymc.backend.jvm.ir.JvmExceptionMessage
import lymc.backend.jvm.ir.JvmFieldSlot
import lymc.backend.jvm.ir.JvmFunction
import lymc.backend.jvm.ir.JvmFunctionSlot
import lymc.backend.jvm.ir.JvmNominalLayout
import lymc.backend.jvm.ir.JvmProgram
import lymc.backend.jvm.ir.JvmStaticMethod
import lymc.backend.jvm.ir.JvmValue
import lymc.backend.jvm.ir.JvmValueType
import lymc.compiler.backend.compileKotlinJvmSources
import lymc.mir.CleanupLoopTransfer

class KotlinJvmCleanupTest {
    @Test fun cleanupUsesTheActualFailureEdgeAndResumesWithTheCleanedState() {
        val flag = JvmEffectType.Data(JvmValueType.Scalar.BOOLEAN)
        val integer = JvmEffectType.Data(JvmValueType.Scalar.INT)
        val issue = JvmEffectType.Nominal(0)
        val marker = JvmFieldSlot(0, 0)
        val method = JvmStaticMethod("ExceptionalEdges", "run")
        val fail = JvmStaticMethod(method.className, "fail")
        val parameters = listOf(flag, flag, flag, integer, integer)
        fun local(slot: Int) = JvmValue.Local(slot)
        fun failure(left: Int, right: Int) = JvmEffectEdge(5, listOf(local(left), local(right)))
        val exception = local(20)
        val left = JvmValue.Parameter(3)
        val right = JvmValue.Parameter(4)
        val captures = listOf(JvmCleanupCapture(8, JvmCleanupResume.Next(14, true, listOf(0, 1)), JvmEffectBinding(21, integer), 1..2),
            JvmCleanupCapture(5, JvmCleanupResume.Raise(9, listOf(1, 0)), JvmEffectBinding(5, issue), 1..2))
        val blocks = listOf(
            JvmEffectBlock(0, parameters.mapIndexed(::JvmEffectBinding),
                listOf(JvmEffectInstruction.Allocate(exception.slot, 0, listOf(left))),
                JvmEffectTerminator.Handle(1, 9, null, 0)),
            JvmEffectBlock(1, emptyList(), emptyList(), JvmEffectTerminator.Cleanup(2, 6, captures, 7,
                JvmCleanupSuccessLayout.DIRECT, JvmCleanupFailureMode.RESTORE_STATE_AND_RETHROW, stateful = true)),
            JvmEffectBlock(2, emptyList(), emptyList(), JvmEffectTerminator.Branch(JvmValue.Parameter(2), 12, 13, null)),
            JvmEffectBlock(3, emptyList(), listOf(
                JvmEffectInstruction.Bind(16, left),
                JvmEffectInstruction.Bind(17, right),
                JvmEffectInstruction.Call(null, fail, listOf(exception), failure(16, 17))),
                JvmEffectTerminator.Raise(exception, failure(16, 17))),
            JvmEffectBlock(4, emptyList(), listOf(
                JvmEffectInstruction.Bind(18, right),
                JvmEffectInstruction.Bind(19, left)), JvmEffectTerminator.Raise(exception, failure(18, 19))),
            JvmEffectBlock(5, listOf(JvmEffectBinding(5, issue), JvmEffectBinding(6, integer), JvmEffectBinding(7, integer)),
                emptyList(), JvmEffectTerminator.CleanupExit(1)),
            JvmEffectBlock(6, listOf(JvmEffectBinding(8, integer), JvmEffectBinding(9, integer)),
                listOf(JvmEffectInstruction.Write(marker, exception, local(8))),
                JvmEffectTerminator.Jump(7, listOf(local(8), local(9)))),
            JvmEffectBlock(7, listOf(JvmEffectBinding(10, integer), JvmEffectBinding(11, integer)),
                emptyList(), JvmEffectTerminator.CleanupExit(1)),
            JvmEffectBlock(8, (21..23).map { JvmEffectBinding(it, integer) }, emptyList(), JvmEffectTerminator.CleanupExit(1)),
            JvmEffectBlock(9, listOf(JvmEffectBinding(12, issue), JvmEffectBinding(13, integer), JvmEffectBinding(14, integer)),
                emptyList(), JvmEffectTerminator.Branch(JvmValue.Parameter(1), 10, 11, null)),
            JvmEffectBlock(10, emptyList(), listOf(JvmEffectInstruction.Read(15, marker, local(12))),
                JvmEffectTerminator.Return(local(15))),
            JvmEffectBlock(11, emptyList(), emptyList(), JvmEffectTerminator.Return(local(13))),
            JvmEffectBlock(12, emptyList(), emptyList(), JvmEffectTerminator.Branch(JvmValue.Parameter(0), 3, 4, null)),
            JvmEffectBlock(13, emptyList(), emptyList(), JvmEffectTerminator.Jump(8, listOf(right, left, right))),
            JvmEffectBlock(14, (24..26).map { JvmEffectBinding(it, integer) }, emptyList(), JvmEffectTerminator.Return(local(24))),
        )
        val entry = JvmFunction("fixture.entry", method, parameters, JvmValueType.Scalar.INT, blocks, 0)
        val throwing = JvmFunction("fixture.fail", fail, listOf(issue), null,
            listOf(JvmEffectBlock(0, listOf(JvmEffectBinding(0, issue)), emptyList(),
                JvmEffectTerminator.Raise(JvmValue.Parameter(0), null))), 0)
        val layout = JvmNominalLayout("fixture.Issue", listOf(JvmNominalLayout.Field("marker", integer)),
            JvmExceptionMessage.Constant("issue"))
        val program = JvmProgram(listOf(0), mapOf(0 to JvmFunctionSlot.Local(entry), 1 to JvmFunctionSlot.Local(throwing)), listOf(layout))
        val invoke = generatedOwner(program, entry).getMethod(method.methodName,
            Boolean::class.java, Boolean::class.java, Boolean::class.java, Int::class.java, Int::class.java)
        assertEquals(2, invoke.invoke(null, true, true, true, 2, 7))
        assertEquals(7, invoke.invoke(null, true, false, true, 2, 7))
        assertEquals(7, invoke.invoke(null, false, true, true, 2, 7))
        assertEquals(2, invoke.invoke(null, false, false, true, 2, 7))
        assertEquals(7, invoke.invoke(null, false, false, false, 2, 7))
    }

    @Test fun loopJumpsUseOnlyTheStateLeftByEachCleanup() {
        val flag = JvmEffectType.Data(JvmValueType.Scalar.BOOLEAN)
        val natural = JvmEffectType.Data(JvmValueType.Scalar.BIG_INTEGER)
        val parameters = listOf(flag, flag, natural)
        val method = JvmStaticMethod("CleanupLoops", "run")
        fun state(first: Int) = listOf(JvmEffectBinding(first, flag), JvmEffectBinding(first + 1, natural))
        fun local(slot: Int) = JvmValue.Local(slot)
        val stop = JvmValue.BooleanValue(false)
        fun advance(slot: Int) = JvmValue.NaturalSuccessor(local(slot))
        fun block(id: Int, end: JvmEffectTerminator, input: List<JvmEffectBinding> = emptyList()) =
            JvmEffectBlock(id, input, emptyList(), end)
        fun jump(target: Int, flag: JvmValue, count: JvmValue) = JvmEffectTerminator.Jump(target, listOf(flag, count))
        fun captures(backPort: Int, exitPort: Int, head: Int, exit: Int) = listOf(
            JvmCleanupCapture(backPort, JvmCleanupResume.Loop(CleanupLoopTransfer.BACK, head, listOf(0, 1)), null, 0..1, JvmCleanupTag.Back),
            JvmCleanupCapture(exitPort, JvmCleanupResume.Loop(CleanupLoopTransfer.EXIT, exit, listOf(0, 1)), null, 0..1, JvmCleanupTag.Exit),
        )
        val blocks = listOf(
            block(0, JvmEffectTerminator.Loop(JvmEffectEdge(1, listOf(JvmValue.Parameter(0), JvmValue.Parameter(2))), 13),
                parameters.mapIndexed(::JvmEffectBinding)),
            block(1, JvmEffectTerminator.Cleanup(2, 11, captures(9, 10, 1, 13), 12,
                JvmCleanupSuccessLayout.TAGGED, JvmCleanupFailureMode.NONE, stateful = true), state(3)),
            block(2, JvmEffectTerminator.Cleanup(3, 8, captures(6, 7, 9, 10), 14,
                JvmCleanupSuccessLayout.TAGGED, JvmCleanupFailureMode.NONE, stateful = true)),
            block(3, JvmEffectTerminator.Branch(local(3), 4, 5, null)),
            block(4, jump(6, local(3), local(4))),
            block(5, jump(7, local(3), local(4))),
            block(6, JvmEffectTerminator.CleanupExit(2), state(5)),
            block(7, JvmEffectTerminator.CleanupExit(2), state(7)),
            block(8, jump(14, stop, advance(10)), state(9)),
            block(9, JvmEffectTerminator.CleanupExit(1), state(13)),
            block(10, JvmEffectTerminator.CleanupExit(1), state(15)),
            block(11, JvmEffectTerminator.Branch(JvmValue.Parameter(1), 15, 16, null), state(17)),
            block(12, JvmEffectTerminator.CleanupExit(1), state(19)),
            block(13, JvmEffectTerminator.Return(local(22)), state(21)),
            block(14, JvmEffectTerminator.CleanupExit(2), state(11)),
            block(15, jump(13, stop, JvmValue.NaturalSuccessor(advance(18)))),
            block(16, jump(12, stop, advance(18))),
        )
        val entry = JvmFunction("fixture.loop", method, parameters, JvmValueType.Scalar.BIG_INTEGER, blocks)
        val invoke = generatedOwner(JvmProgram(listOf(entry)), entry).getMethod(method.methodName,
            Boolean::class.java, Boolean::class.java, BigInteger::class.java)
        val initial = BigInteger.valueOf(5)
        assertEquals(BigInteger.valueOf(9), invoke.invoke(null, true, false, initial))
        assertEquals(BigInteger.valueOf(7), invoke.invoke(null, false, false, initial))
        assertEquals(BigInteger.valueOf(8), invoke.invoke(null, true, true, initial))
    }

    private fun generatedOwner(program: JvmProgram, entry: JvmFunction): Class<*> {
        val owner = entry.method.className
        val source = buildString {
            appendLine("object $owner {")
            writeJvmMethods(program, KotlinValues(owner), null, setOf(entry.method), exportsLibrary = false) { false }
            appendLine("}")
        }
        val classes = compileKotlinJvmSources(mapOf("$owner.kt" to source))
        val loader = object : ClassLoader(javaClass.classLoader) {
            override fun findClass(name: String): Class<*> {
                val bytes = classes[name.replace('.', '/') + ".class"] ?: throw ClassNotFoundException(name)
                return defineClass(name, bytes, 0, bytes.size)
            }
        }
        return loader.loadClass(owner)
    }
}
