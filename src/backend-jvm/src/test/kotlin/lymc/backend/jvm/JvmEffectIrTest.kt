package lymc.backend.jvm

import java.lang.reflect.Modifier
import java.nio.file.Path
import kotlin.test.Test
import kotlin.test.assertContains
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertIs
import kotlin.test.assertNotSame
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertSame
import kotlin.test.assertTrue
import lymc.artifact.ArtifactIdentity
import lymc.backend.jvm.abi.JvmNominalAbi
import lymc.backend.jvm.application.CheckedJvmLinkPlan
import lymc.backend.jvm.application.JvmLibraryInput
import lymc.backend.jvm.application.LibraryRequirement
import lymc.backend.jvm.application.defaultJvmTarget
import lymc.backend.jvm.application.libraryFunctionOwner
import lymc.backend.jvm.application.publishJvmArchive
import lymc.backend.jvm.ir.JvmEffectBlock
import lymc.backend.jvm.ir.JvmEffectEdge
import lymc.backend.jvm.ir.JvmEffectInstruction
import lymc.backend.jvm.ir.JvmEffectTerminator
import lymc.backend.jvm.ir.JvmEffectType
import lymc.backend.jvm.ir.JvmFunction
import lymc.backend.jvm.ir.JvmNominalLayout
import lymc.backend.jvm.ir.JvmProgram
import lymc.backend.jvm.ir.JvmStaticMethod
import lymc.backend.jvm.ir.JvmValue
import lymc.backend.jvm.ir.JvmValueAdaptation
import lymc.backend.jvm.ir.JvmValueType
import lymc.backend.jvm.ir.canonicalValueLayout
import lymc.backend.jvm.ir.effectMethodSignature
import lymc.backend.jvm.kotlin.KotlinValues
import lymc.backend.jvm.kotlin.renderNominalClassSources
import lymc.backend.jvm.kotlin.writeJvmMethods
import lymc.backend.jvm.lowering.lowerJvmProgram
import lymc.backend.jvm.validation.CheckedJvmEffect
import lymc.backend.jvm.validation.JvmValueVerification
import lymc.compiler.backend.compileKotlinJvmSources
import lymc.mir.MirArray
import lymc.mir.MirBuiltinScalars
import lymc.mir.MirCallable
import lymc.mir.MirConstructor
import lymc.mir.MirDataType
import lymc.mir.MirEffectBinding
import lymc.mir.MirEffectBlock
import lymc.mir.MirEffectField
import lymc.mir.MirEffectEdge
import lymc.mir.MirEffectInstruction
import lymc.mir.MirProgram
import lymc.mir.MirEffectTerminator
import lymc.mir.MirEffectType
import lymc.mir.MirExceptionMessage
import lymc.mir.MirFunction
import lymc.mir.MirNominalLayout
import lymc.mir.MirNominalType
import lymc.mir.MirParentConstructor
import lymc.mir.MirRecord
import lymc.mir.MirResultType
import lymc.mir.MirTypeParameter
import lymc.mir.MirValue
import lymc.mir.MirVirtualMember
import lymc.mir.MirVirtualMemberKind
import org.junit.jupiter.api.io.TempDir

class JvmEffectIrTest {
    @Test fun anAppliedOverrideUsesTheGenericRootsPhysicalSlot() {
        val element = MirTypeParameter(0)
        val flag = MirBuiltinScalars.booleanType
        val abstractValue = MirEffectType.TypeParameter(element)
        val boolean = MirEffectType.Data(flag)
        val root = MirNominalType("fixture.Slot", 0, listOf(element))
        val applied = MirNominalType(root.owner, 1, listOf(flag))
        val derived = MirNominalType("fixture.Marked")
        val slot = "fixture.Slot.choose"
        fun primary(type: MirNominalType, parameter: MirEffectType) = MirNominalLayout(type,
            listOf(MirEffectField(type, "current", parameter)), open = true, erasedStorage = mapOf(0 to 0),
            virtualMembers = listOf(MirVirtualMember(slot, MirVirtualMemberKind.OPEN, 0, listOf(parameter), parameter)),
            virtualDeclaration = root)
        val subclass = MirNominalLayout(derived, emptyList(), parent = applied, constructorParameters = listOf(boolean),
            mutableArguments = emptyList(), parentConstructor = MirParentConstructor.Local(listOf(MirValue.Parameter(0))),
            virtualMembers = listOf(MirVirtualMember(slot, MirVirtualMemberKind.OVERRIDE, 1, listOf(boolean), boolean)))
        fun worker(name: String, receiver: MirNominalType, parameter: MirEffectType, result: MirResultType, value: MirValue): MirFunction {
            val inputs = listOf(MirEffectType.Nominal(receiver), parameter)
            return MirFunction(name, inputs, result, listOf(MirEffectBlock(0, inputs.mapIndexed(::MirEffectBinding),
                emptyList(), MirEffectTerminator.Return(value))))
        }
        val baseWorker = worker("fixture.Slot.chooseBody", root, abstractValue, element, MirValue.BlockLocal(1))
        val overrideWorker = worker("fixture.Marked.chooseBody", derived, boolean, flag,
            MirValue.Constructor(flag, MirConstructor(MirBuiltinScalars.trueConstructor)))
        val program = MirProgram(listOf(baseWorker, overrideWorker), listOf(primary(root, abstractValue), primary(applied, boolean), subclass),
            roots = emptyList())
        val config = defaultJvmTarget(JvmStaticMethod("fixture.Library", "implementation"))
        val target = lowerJvmProgram(program, config, program.roots, emptyMap())
        CheckedJvmEffect.verifyProgram(program, null, target, config, emptyMap())
        val abi = JvmNominalAbi(target.layouts, setOf(0, 2))
        val classes = compileKotlinJvmSources(renderNominalClassSources(abi, abi.valueAbi, target))
        for (entry in abi.ownedProviderClasses.values) entry.verifyImplementation(classes.getValue(entry.classEntry))
        val loader = object : ClassLoader(javaClass.classLoader) {
            override fun findClass(name: String): Class<*> {
                val bytes = classes[name.replace('.', '/') + ".class"] ?: throw ClassNotFoundException(name)
                return defineClass(name, bytes, 0, bytes.size)
            }
        }
        assertEquals("fixture.Slot", abi.className(0))
        assertEquals("fixture.Marked", abi.className(2))
        val parent = loader.loadClass("fixture.Slot")
        val child = loader.loadClass("fixture.Marked")
        val method = parent.getMethod("choose", Any::class.java)
        assertEquals(false, method.invoke(parent.getConstructor(Any::class.java).newInstance(true), false))
        assertEquals(true, method.invoke(child.getConstructor(Boolean::class.java).newInstance(false), false))
    }

    @Test fun indexedObjectsCopyOnlyAtBoundariesAndWriteThroughTheActualCarrier() {
        fun array(element: MirResultType, mutable: Boolean) = MirDataType(
            if (mutable) "fixture.MutableArray" else "fixture.Array", MirArray(element, mutable = mutable),
        )
        val int = MirBuiltinScalars.int32Type
        val element = MirTypeParameter(0)
        val initial = array(int, mutable = false)
        val actual = array(int, mutable = true)
        val owned = array(element, mutable = true)
        val frozen = array(element, mutable = false)

        fun copy(name: String, from: MirDataType, to: MirDataType, allocate: Boolean): MirFunction {
            val parameter = MirEffectType.Data(from)
            val input = MirValue.BlockLocal(0)
            val result = MirEffectBinding(1, MirEffectType.Data(to))
            val copy = if (allocate) MirEffectInstruction.AllocateIndexed(result, input, from)
                else MirEffectInstruction.SnapshotIndexed(result, input, from)
            return MirFunction(name, listOf(parameter), to, listOf(
                MirEffectBlock(0, listOf(MirEffectBinding(0, parameter)), listOf(copy),
                    MirEffectTerminator.Return(MirValue.BlockLocal(result.slot))),
            ))
        }

        fun replace(name: String, carrier: MirDataType, element: MirResultType, valueType: MirEffectType): MirFunction {
            val array = MirEffectType.Data(carrier)
            val size = MirEffectType.Data(MirBuiltinScalars.sizeType)
            val types = listOf(array, array, size, size, valueType, valueType)
            val parameters = types.mapIndexed(::MirEffectBinding)
            val receiver = MirValue.BlockLocal(0)
            val index = MirValue.BlockLocal(2)
            val reply = MirEffectBinding(6, valueType)
            return MirFunction(name, types, element, listOf(
                MirEffectBlock(0, parameters, listOf(
                    MirEffectInstruction.WriteIndexed(receiver, index, MirValue.BlockLocal(4), carrier),
                    MirEffectInstruction.ReadIndexed(reply, receiver, index, carrier),
                ), MirEffectTerminator.Return(MirValue.BlockLocal(reply.slot))),
            ))
        }

        val snapshotParameter = MirEffectType.Data(actual)
        val snapshotResult = MirEffectBinding(1, MirEffectType.Data(initial))
        val snapshotViaLibraryShape = MirFunction("fixture.snapshotViaShared", listOf(snapshotParameter), initial, listOf(
            MirEffectBlock(0, listOf(MirEffectBinding(0, snapshotParameter)), listOf(
                MirEffectInstruction.Call(snapshotResult, 1, listOf(MirValue.BlockLocal(0)), typeArguments = mapOf(0 to int)),
            ), MirEffectTerminator.Return(MirValue.BlockLocal(snapshotResult.slot))),
        ))
        val text = MirBuiltinScalars.textType
        val nestedInitial = array(initial, mutable = false)
        val nestedMutable = array(initial, mutable = true)
        val size = MirBuiltinScalars.sizeType
        val length = MirFunction("fixture.length", listOf(snapshotParameter), size, listOf(
            MirEffectBlock(0, listOf(MirEffectBinding(0, snapshotParameter)), emptyList(),
                MirEffectTerminator.Return(MirValue.ArrayLength(actual, MirValue.BlockLocal(0), size))),
        ))
        val references = List(3) { snapshotParameter }
        val identity = MirFunction("fixture.sameRef", references, MirBuiltinScalars.booleanType, listOf(
            MirEffectBlock(0, references.mapIndexed(::MirEffectBinding), emptyList(),
                MirEffectTerminator.Return(MirValue.SameRef(MirValue.BlockLocal(0), MirValue.BlockLocal(1)))),
        ))
        val workers = listOf(copy("fixture.allocate", initial, actual, allocate = true),
            copy("fixture.snapshot", owned, frozen, allocate = false),
            replace("fixture.replace", actual, int, MirEffectType.Data(int)),
            replace("fixture.sharedReplace", owned, element, MirEffectType.TypeParameter(element)),
            copy("fixture.closedSnapshot", actual, initial, allocate = false), snapshotViaLibraryShape,
            copy("fixture.closedTextSnapshot", array(text, mutable = true), array(text, mutable = false), allocate = false),
            copy("fixture.allocateNested", nestedInitial, nestedMutable, allocate = true),
            copy("fixture.snapshotNested", nestedMutable, nestedInitial, allocate = false), length, identity)
        val program = MirProgram(workers, roots = workers.indices.toList())
        val config = defaultJvmTarget(JvmStaticMethod("Indexed", "lymEntry"))
        val lowered = lowerJvmProgram(program, config, program.roots, emptyMap())
        fun verify(candidate: JvmProgram) = CheckedJvmEffect.verifyProgram(program, null, candidate, config, emptyMap())
        verify(lowered)
        val worker = lowered.localAt(2)
        val block = worker.blocks.single()
        val write = assertIs<JvmEffectInstruction.WriteIndexed>(block.instructions.first())
        for ((operand, replacement) in listOf(
            "receiver" to write.copy(receiver = JvmValue.Parameter(1)),
            "index" to write.copy(index = JvmValue.Parameter(3)),
            "value" to write.copy(value = JvmValue.Parameter(5)),
        )) {
            val altered = JvmEffectBlock(block.id, block.parameters, listOf(replacement, block.instructions[1]), block.terminator)
            val wrong = JvmFunction(worker.sourceName, worker.method, worker.parameters, worker.result, listOf(altered))
            assertContains(assertFailsWith<IllegalArgumentException> {
                verify(lowered.withBodies(lowered.functions.map { if (it === worker) wrong else it }))
            }.message.orEmpty(), "changes the $operand of indexed write")
        }
        val identityWorker = lowered.localAt(workers.lastIndex)
        val identityBlock = identityWorker.blocks.single()
        val returned = assertIs<JvmEffectTerminator.Return>(identityBlock.terminator)
        val comparison = assertIs<JvmValue.ReferenceEquals>(returned.value)
        val altered = JvmEffectBlock(identityBlock.id, identityBlock.parameters, identityBlock.instructions,
            returned.copy(value = comparison.copy(right = JvmValue.Parameter(2))))
        val wrongIdentity = JvmFunction(identityWorker.sourceName, identityWorker.method, identityWorker.parameters,
            identityWorker.result, listOf(altered))
        assertContains(assertFailsWith<IllegalArgumentException> {
            verify(lowered.withBodies(lowered.functions.map { if (it === identityWorker) wrongIdentity else it }))
        }.message.orEmpty(), "changes the local operand")

        val index = MirDataType("fixture.Index", MirRecord(MirConstructor("fixture.Index.of", listOf(size))))
        val callback = MirCallable(index, element)
        val fillBody = MirValue.Tabulate(frozen, size, MirValue.Parameter(0), callback,
            MirValue.Lambda(callback, MirValue.Parameter(1)))
        val fill = MirProgram(listOf(MirFunction("fixture.fill", listOf(size, element), frozen, fillBody)))
        val fillConfig = defaultJvmTarget(JvmStaticMethod("Indexed", "fill"))
        val loweredFill = lowerJvmProgram(fill, fillConfig, fill.roots, emptyMap())
        val fillMethod = loweredFill.localAt(0).method
        JvmValueVerification(fillConfig::canonicalValueLayout, { fillMethod })
            .check(fillBody, checkNotNull(loweredFill.localAt(0).returnExpression))

        val abi = JvmNominalAbi(emptyList(), emptySet())
        val source = buildString {
            appendLine("object Indexed {")
            val values = KotlinValues("Indexed", abi.valueAbi)
            writeJvmMethods(lowered, values, abi, lowered.functions.mapTo(mutableSetOf()) { it.method },
                exportsLibrary = false) { false }
            writeJvmMethods(loweredFill, values, abi, setOf(fillMethod), exportsLibrary = false) { true }
            values.writeTypeDeclarations(this)
            appendLine("}")
        }
        val classes = compileKotlinJvmSources(mapOf("Indexed.kt" to source))
        val generated = object : ClassLoader(javaClass.classLoader) {
            override fun findClass(name: String): Class<*> {
                val bytes = classes[name.replace('.', '/') + ".class"] ?: throw ClassNotFoundException(name)
                return defineClass(name, bytes, 0, bytes.size)
            }
        }.loadClass("Indexed")
        fun method(index: Int) = generated.declaredMethods.single { it.name == lowered.localAt(index).method.methodName }
        fun call(index: Int, vararg arguments: Any): Any = method(index).invoke(null, *arguments)
        val original = intArrayOf(2, 3)
        val live = assertIs<Array<*>>(call(0, original))
        val snapshot = assertIs<Array<*>>(call(1, live))
        assertNotSame<Any>(original, live)
        assertNotSame(live, snapshot)
        val alias = live
        val distinct = call(0, original)
        assertEquals(true, call(workers.lastIndex, live, alias, distinct))
        assertEquals(false, call(workers.lastIndex, live, distinct, alias))
        assertEquals(11, call(2, alias, original, 0, 1, 11, 99))
        assertEquals(13, call(3, live, original, 0, 1, 13, 99))
        assertEquals(listOf(13, 3), alias.toList())
        assertEquals(listOf(2, 3), original.toList())
        assertEquals(original.toList(), snapshot.toList())
        val empty = intArrayOf()
        assertNotSame(call(0, empty), call(0, empty))
        val payload = StringBuilder("same reference")
        val filled = assertIs<Array<*>>(generated.getMethod(fillMethod.methodName, Int::class.java, Any::class.java)
            .invoke(null, 2, payload))
        assertSame<Class<*>>(arrayOf<Any>().javaClass, filled.javaClass)
        assertEquals(2, filled.size)
        filled.forEach { assertSame(payload, it) }
        val refs = arrayOf(payload)
        val shallow = assertIs<Array<*>>(call(1, refs))
        assertSame<Class<*>>(refs.javaClass, shallow.javaClass)
        assertNotSame(refs, shallow)
        assertSame(payload, shallow.single())

        assertSame(Any::class.java, method(2).parameterTypes.first())
        val boxed = arrayOf<Any>(2, 3)
        assertEquals(2, call(9, live))
        assertEquals(2, call(9, boxed))
        val nativeSnapshot = assertIs<IntArray>(call(4, boxed))
        assertEquals(11, call(2, boxed, original, 0, 1, 11, 99))
        assertEquals(13, call(3, boxed, original, 0, 1, 13, 99))
        assertEquals(listOf(13, 3), boxed.toList())
        assertEquals(listOf(2, 3), nativeSnapshot.toList())
        assertEquals(listOf(13, 3), assertIs<IntArray>(call(5, boxed)).toList())
        val textPayload = payload.toString()
        val textSnapshot = assertIs<Array<*>>(call(6, arrayOf<Any>(textPayload)))
        assertSame<Class<*>>(arrayOf("").javaClass, textSnapshot.javaClass)
        assertSame(textPayload, textSnapshot.single())

        val nested = arrayOf(intArrayOf(1, 2))
        val mutableNested = assertIs<Array<*>>(call(7, nested))
        assertSame<Class<*>>(arrayOf<Any>().javaClass, mutableNested.javaClass)
        assertSame(nested.single(), mutableNested.single())
        val boxedInner = arrayOf<Any>(8, 9)
        assertSame(boxedInner, call(3, mutableNested, nested, 0, 0, boxedInner, nested.single()))
        assertSame(boxedInner, mutableNested.single())
        val restored = assertIs<Array<*>>(call(8, mutableNested))
        assertSame<Class<*>>(nested.javaClass, restored.javaClass)
        assertEquals(listOf(8, 9), assertIs<IntArray>(restored.single()).toList())
        assertEquals(listOf(1, 2), nested.single().toList())
    }

    @Test fun classOnlyImplementationCanCallItsHiddenStaticWorker(@TempDir directory: Path) {
        val flag = MirBuiltinScalars.booleanType
        val value = MirEffectType.Data(flag)
        val pair = MirDataType("fixture.Pair", MirRecord(MirConstructor("fixture.Pair.mk", listOf(flag, flag))))
        val nominal = MirNominalType("fixture.Cell")
        val slot = "fixture.Cell.run"
        val receiver = MirEffectType.Nominal(nominal)
        val method = MirFunction("fixture.Cell.runBody", listOf(receiver, value), flag, listOf(
            MirEffectBlock(0, listOf(MirEffectBinding(0, receiver), MirEffectBinding(1, value)),
                listOf(MirEffectInstruction.Call(MirEffectBinding(2, MirEffectType.Data(pair)), 1, listOf(MirValue.BlockLocal(1)))),
                MirEffectTerminator.Return(MirValue.ReadField(pair, 0, MirValue.BlockLocal(2)))),
        ))
        val helper = MirFunction("fixture.helper", listOf(value), pair, listOf(
            MirEffectBlock(0, listOf(MirEffectBinding(0, value)),
                listOf(MirEffectInstruction.Call(MirEffectBinding(1, value), 2, listOf(MirValue.BlockLocal(0)))),
                MirEffectTerminator.Return(MirValue.ConstructRecord(pair, List(2) { MirValue.BlockLocal(1) }))),
        ))
        val leaf = MirFunction("fixture.leaf", listOf(value), flag, listOf(
            MirEffectBlock(0, listOf(MirEffectBinding(0, value)), emptyList(), MirEffectTerminator.Return(MirValue.BlockLocal(0))),
        ))
        val layout = MirNominalLayout(nominal, emptyList(), open = true,
            virtualMembers = listOf(MirVirtualMember(slot, MirVirtualMemberKind.OPEN, 0, listOf(value), value)))
        val program = MirProgram(listOf(method, helper, leaf), listOf(layout), roots = emptyList())
        val identity = ArtifactIdentity.content(byteArrayOf(1))
        val config = defaultJvmTarget(JvmStaticMethod(libraryFunctionOwner(nominal.owner), "implementation"))
        val lowered = lowerJvmProgram(program, config, program.roots, emptyMap())
        CheckedJvmEffect.verifyProgram(program, null, lowered, config, emptyMap())
        val abi = JvmNominalAbi(lowered.layouts, setOf(0), implementationsFor = { lowered.staticCalleesOf(program, it) })
        val owner = lowered.localAt(1).method.className
        assertEquals("fixture.\$Fns", owner)
        assertEquals("fixture.Cell", abi.className(0))
        assertEquals(setOf("lym/abi/Pair\$ZZ.class"), abi.valueAbi.storageClasses.keys)
        val implementation = buildString {
            appendLine("package ${owner.substringBeforeLast('.')}")
            appendLine("object `${owner.substringAfterLast('.')}` {")
            val values = KotlinValues(owner, abi.valueAbi, lowered.layouts, nominalAbi = abi)
            writeJvmMethods(lowered, values, abi, emptySet(), exportsLibrary = true, sharedHelpers = abi.implementationMethods) { false }
            appendLine("}")
        }
        val file = directory.resolve("provider.jar")
        val standalone = CheckedJvmLinkPlan(emptyMap(), emptyMap()).link(emptyList())
        val digest = publishJvmArchive(mapOf("LymLibrary.kt" to implementation), emptyList(), standalone, file, identity,
            renderNominalClassSources(abi, abi.valueAbi, lowered), abi.ownedProviderClasses, abi.valueAbi.storageClasses)
        val slotAbi = abi.ownedProviderClasses.getValue(nominal.owner).abi
        val client = CheckedJvmLinkPlan(mapOf(nominal.owner to LibraryRequirement(identity.hex, slotAbi)),
            mapOf(nominal.owner to identity.hex))
        val classes = client.link(listOf(JvmLibraryInput(file, digest))).classesWith(emptyMap())
        val loader = object : ClassLoader(javaClass.classLoader) {
            override fun findClass(name: String): Class<*> {
                val bytes = classes[name.replace('.', '/') + ".class"] ?: throw ClassNotFoundException(name)
                return defineClass(name, bytes, 0, bytes.size)
            }
        }
        val cell = loader.loadClass(assertNotNull(abi.className(0)))
        val instance = cell.getConstructor().newInstance()
        assertEquals(true, cell.getMethod("run", Boolean::class.java).invoke(instance, true))
        assertEquals(false, cell.getMethod("run", Boolean::class.java).invoke(instance, false))
        assertTrue(lowered.roots.isEmpty())
        val support = loader.loadClass(lowered.localAt(1).method.className)
        assertTrue(support.getDeclaredMethod(lowered.localAt(1).method.methodName, Boolean::class.java).isSynthetic)
        assertTrue(Modifier.isPrivate(support.getDeclaredMethod(lowered.localAt(2).method.methodName, Boolean::class.java).modifiers))
    }

    @Test fun genericEffectImportAdaptsOnlyTheNormalReplyAndKeepsTheExceptionalEdge() {
        val typeParameter = MirTypeParameter(0)
        val abstractSlot = MirEffectType.TypeParameter(typeParameter)
        val boolean = MirBuiltinScalars.booleanType
        val booleanSlot = MirEffectType.Data(boolean)
        val fault = MirNominalType("library.Fault")
        val callee = MirFunction("library.choose", listOf(abstractSlot, abstractSlot), typeParameter, emptyList(),
            exceptionType = fault, importedInterface = true)
        val call = MirEffectInstruction.Call(MirEffectBinding(2, booleanSlot), 1,
            listOf(MirValue.BlockLocal(0), MirValue.BlockLocal(1)), MirEffectEdge(2, listOf(MirValue.BlockLocal(1))),
            typeArguments = mapOf(0 to boolean))
        val entry = MirFunction("client.run", listOf(booleanSlot, booleanSlot), boolean, listOf(
            MirEffectBlock(0, listOf(MirEffectBinding(0, booleanSlot), MirEffectBinding(1, booleanSlot)), emptyList(),
                MirEffectTerminator.Handle(1, 2, null, fault)),
            MirEffectBlock(1, emptyList(), listOf(call), MirEffectTerminator.Return(MirValue.BlockLocal(2))),
            MirEffectBlock(2, listOf(MirEffectBinding(3, MirEffectType.Nominal(fault)), MirEffectBinding(4, booleanSlot)),
                emptyList(), MirEffectTerminator.Return(MirValue.BlockLocal(4))),
        ))
        val faultLayout = MirNominalLayout(fault, emptyList(), MirExceptionMessage.Constant("failure"))
        val program = MirProgram(listOf(entry, callee), listOf(faultLayout))
        val config = defaultJvmTarget(JvmStaticMethod("Client", "lymEntry"))
        val method = JvmStaticMethod("library.Worker", "choose")
        val signature = config.effectMethodSignature(callee, mapOf(fault to 0), method)
        val externals = mapOf(callee.name to signature)
        val lowered = lowerJvmProgram(program, config, program.roots, externals)
        fun verify(target: JvmProgram) = CheckedJvmEffect.verifyProgram(program, null, target, config, externals)
        verify(lowered)
        val abi = JvmNominalAbi(lowered.layouts, setOf(0), physicalSignatures = listOf(signature))
        assertEquals("(Ljava/lang/Object;Ljava/lang/Object;)Ljava/lang/Object;", abi.methodDescriptor(signature.parameters, signature.result))

        val body = lowered.entry
        val protected = body.blocks.single { it.id == 1 }
        val emitted = assertIs<JvmEffectInstruction.Call>(protected.instructions.single())
        assertEquals(JvmValueAdaptation.between(JvmValueType.Erased, JvmValueType.Scalar.BOOLEAN), emitted.resultAdapter)
        fun changedCall(
            arguments: List<JvmValue> = emitted.arguments,
            resultAdapter: JvmValueAdaptation? = emitted.resultAdapter,
            exceptional: JvmEffectEdge? = emitted.exceptional,
        ) = JvmEffectInstruction.Call(emitted.target, emitted.method, arguments, exceptional, resultAdapter)

        for ((changed, message) in listOf(
            changedCall(arguments = emitted.arguments.reversed()) to "changes an operand",
            changedCall(resultAdapter = null) to "changes the normal result adapter",
            changedCall(exceptional = null) to "changes the exceptional edge",
        )) {
            val blocks = body.blocks.map { block ->
                if (block === protected) JvmEffectBlock(block.id, block.parameters, listOf(changed), block.terminator) else block
            }
            val candidate = lowered.withBodies(listOf(JvmFunction(body.sourceName, body.method, body.parameters, body.result, blocks)))
            assertContains(assertFailsWith<IllegalArgumentException> { verify(candidate) }.message.orEmpty(), message)
        }

        val client = buildString {
            appendLine("object Client {")
            val values = KotlinValues("Client", abi.valueAbi, lowered.layouts, nominalAbi = abi)
            writeJvmMethods(lowered, values, abi, setOf(body.method), exportsLibrary = false) { false }
            appendLine("}")
        }
        val provider = """
            package library
            object Worker {
                @JvmStatic fun choose(first: Any, second: Any): Any =
                    if (first == true) first else throw ${abi.className(0)}()
            }
        """.trimIndent()
        val classes = abi.classes + compileKotlinJvmSources(mapOf("Client.kt" to client, "Worker.kt" to provider), listOf(abi.classes))
        val loader = object : ClassLoader(javaClass.classLoader) {
            override fun findClass(name: String): Class<*> {
                val bytes = classes[name.replace('.', '/') + ".class"] ?: throw ClassNotFoundException(name)
                return defineClass(name, bytes, 0, bytes.size)
            }
        }
        val invoke = loader.loadClass("Client").getMethod("lymEntry", Boolean::class.java, Boolean::class.java)
        assertEquals(true, invoke.invoke(null, true, false))
        assertEquals(true, invoke.invoke(null, false, true))
        assertEquals(false, invoke.invoke(null, false, false))
    }

    @Test fun rejectsAnIndirectLocalSpecializationFromTheSharedJvmAbi() {
        val outer = JvmNominalLayout("fixture.Head", listOf(JvmNominalLayout.Field("next", JvmEffectType.Nominal(1))))
        val number = JvmEffectType.Data(JvmValueType.Scalar.BIG_INTEGER)
        val closed = JvmNominalLayout("fixture.Stamp", listOf(JvmNominalLayout.Field("value", number)), instance = 0)
        val failure = assertFailsWith<IllegalArgumentException> { JvmNominalAbi(listOf(outer, closed), setOf(0)) }
        assertContains(failure.message.orEmpty(), "shared JVM nominal layout 'fixture.Stamp' cannot use a local specialization")
    }

    @Test fun aSharedNominalCarrierChecksTheClassBytesOfEveryInstance() {
        fun stamp(instance: Int, scalar: JvmValueType.Scalar): JvmNominalLayout =
            JvmNominalLayout("fixture.Stamp", listOf(JvmNominalLayout.Field("value", JvmEffectType.Data(scalar))),
                instance = instance, erasedStorage = emptyMap())

        val first = stamp(0, JvmValueType.Scalar.BIG_INTEGER)
        val second = stamp(1, JvmValueType.Scalar.BIG_INTEGER)
        val abi = JvmNominalAbi(listOf(first, second), setOf(0))
        assertEquals(1, abi.classes.size)
        assertEquals(assertNotNull(abi.className(0)), abi.className(1))

        val inconsistent = stamp(1, JvmValueType.Scalar.BOOLEAN)
        val failure = assertFailsWith<IllegalArgumentException> { JvmNominalAbi(listOf(first, inconsistent), setOf(0)) }
        assertContains(failure.message.orEmpty(), "have different class bytes")

        val numbers = JvmValueType.Product(listOf(JvmValueType.Scalar.BIG_INTEGER, JvmValueType.Scalar.BIG_INTEGER))
        val flags = JvmValueType.Product(listOf(JvmValueType.Scalar.BOOLEAN, JvmValueType.Scalar.BOOLEAN))
        val specialized = listOf(numbers, flags).mapIndexed { instance, payload ->
            JvmNominalLayout("fixture.Cell", listOf(JvmNominalLayout.Field("payload", JvmEffectType.Data(payload))),
                instance = instance, erasedStorage = mapOf(0 to 0))
        }
        val implementation = JvmNominalAbi(specialized, setOf(0))
        val contract = JvmNominalAbi(specialized, setOf(0), includeOtherInstances = false)
        assertEquals(implementation.className(0), implementation.className(1))
        assertNotNull(implementation.valueAbi.className(flags))
        assertNotNull(contract.valueAbi.className(numbers))
        assertNull(contract.valueAbi.className(flags))
    }
}
