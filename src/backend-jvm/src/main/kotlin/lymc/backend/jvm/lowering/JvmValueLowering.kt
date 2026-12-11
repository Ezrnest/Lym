package lymc.backend.jvm.lowering

import java.math.BigInteger
import lymc.backend.jvm.ir.JvmDataLayout
import lymc.backend.jvm.ir.JvmFunction
import lymc.backend.jvm.ir.JvmStaticMethod
import lymc.backend.jvm.ir.JvmTargetConfig
import lymc.backend.jvm.ir.JvmValue
import lymc.backend.jvm.ir.JvmValueAdaptation
import lymc.backend.jvm.ir.JvmValueType
import lymc.backend.jvm.ir.callArgumentAdapter
import lymc.backend.jvm.ir.callNormalResultAdapter
import lymc.backend.jvm.ir.canonicalValueLayout
import lymc.backend.jvm.ir.fieldStorageAdapter
import lymc.backend.jvm.ir.jvmResultCarrier
import lymc.backend.jvm.ir.jvmType
import lymc.backend.jvm.ir.nominalLayouts
import lymc.mir.MirBuiltinScalars
import lymc.mir.MirCallable
import lymc.mir.MirDataType
import lymc.mir.MirFunction
import lymc.mir.MirNominalType
import lymc.mir.MirNominalLayout
import lymc.mir.MirResultType
import lymc.mir.MirValue
import lymc.mir.MirValueType

internal fun JvmTargetConfig.lowerNominalLayouts(layouts: List<MirNominalLayout>, classSlots: Map<MirNominalType, Int>) =
    nominalLayouts(layouts, classSlots, JvmValueLowering({ canonicalValueLayout(it, classSlots) }, {
        throw IllegalArgumentException("a JVM parent constructor argument cannot call a worker")
    }, classSlots = classSlots)::lower)

/** The checked entry block links its parameter slots to JVM argument positions. */
internal class JvmValueLowering(
    private val layoutOf: (MirValueType) -> JvmDataLayout,
    private val methodFor: (Int) -> JvmStaticMethod,
    private val entryParameterOrdinals: Map<Int, Int> = emptyMap(),
    private val classSlots: Map<MirNominalType, Int> = emptyMap(),
    private val functionAt: (Int) -> MirFunction = { error("a JVM parent constructor argument cannot call a worker") },
    private val nominalLocalType: (Int) -> MirNominalType? = { null },
    private val loopRegion: (MirValue.While) -> JvmFunction = { error("loop region requires an enclosing JVM body") },
) {
    private fun arrayType(type: MirDataType): JvmValueType.Array =
        (layoutOf(type) as? JvmDataLayout.ArrayData)?.type
            ?: throw IllegalArgumentException("expected a JVM array layout for '${type.classifier}'")

    private fun callable(type: MirCallable): JvmValueType.Callable =
        (layoutOf(type) as JvmDataLayout.Function).type

    fun lower(value: MirValue): JvmValue = when (value) {
        MirValue.ErasedOperand -> JvmValue.UnitValue
        is MirValue.Parameter -> JvmValue.Parameter(value.slot)
        is MirValue.Local -> JvmValue.Local(value.slot)
        is MirValue.BlockLocal ->
            entryParameterOrdinals[value.slot]?.let { JvmValue.Parameter(it) } ?: JvmValue.Local(value.slot)
        is MirValue.Unreachable -> JvmValue.Unreachable(layoutOf(value.type).type)
        is MirValue.Let -> JvmValue.Let(value.type.jvmType(classSlots, layoutOf), lower(value.initializer), lower(value.body))
        is MirValue.While -> JvmValue.Region(loopRegion(value), value.captures.map { lower(it.operand) })
        is MirValue.Lambda -> JvmValue.Lambda(callable(value.type), lower(value.body))
        is MirValue.Invoke -> JvmValue.Invoke(callable(value.type), value.steps, lower(value.function), value.arguments.map(::lower))
        is MirValue.Match -> {
            fun branch(constructor: String): JvmValue = lower(value.cases.single { it.constructor.name == constructor }.body)
            val subject = lower(value.subject)
            when (val layout = layoutOf(value.subjectType)) {
                is JvmDataLayout.BooleanData -> JvmValue.BooleanMatch(subject,
                    branch(layout.trueConstructor), branch(layout.falseConstructor))
                is JvmDataLayout.NaturalData -> JvmValue.NaturalMatch(subject,
                    branch(layout.zeroConstructor), branch(layout.successorConstructor))
                is JvmDataLayout.IntegerData -> JvmValue.IntegerMatch(subject,
                    branch(layout.nonNegativeConstructor), branch(layout.negativeSuccessorConstructor))
                is JvmDataLayout.Record -> JvmValue.RecordMatch(layout, subject, lower(value.cases.single().body))
                is JvmDataLayout.Variant -> JvmValue.VariantMatch(layout.type, subject, layout.type.constructors.map { branch(it.name) })
                else -> throw IllegalArgumentException("no JVM case layout for '${value.subjectType.classifier}'")
            }
        }
        is MirValue.Natural -> {
            require(layoutOf(value.type) is JvmDataLayout.NaturalData) { "expected a natural JVM layout" }
            JvmValue.Natural(value.value)
        }
        is MirValue.Text -> {
            require(layoutOf(MirBuiltinScalars.textType) is JvmDataLayout.NativeText) { "expected a UTF-16 JVM layout" }
            JvmValue.Text(value.value)
        }
        is MirValue.Float64 -> {
            require(layoutOf(MirBuiltinScalars.float64Type) == JvmDataLayout.Float64Data) { "expected a native JVM double layout" }
            JvmValue.Float64(value.bits)
        }
        is MirValue.Intrinsic -> {
            val type = requireNotNull(value.operation.jvmResultCarrier(value.type, layoutOf)) {
                "unsupported JVM layout for '${value.operation.id}'"
            }
            JvmValue.Intrinsic(value.operation, type, value.operands.map(::lower))
        }
        is MirValue.Constructor -> when (val layout = layoutOf(value.type)) {
            JvmDataLayout.UnitData -> {
                require(value.constructor.name == MirBuiltinScalars.unitConstructor && value.fields.isEmpty()) {
                    "no JVM Unit constructor '${value.constructor.name}'"
                }
                JvmValue.UnitValue
            }
            is JvmDataLayout.BooleanData -> when (value.constructor.name) {
                layout.falseConstructor -> JvmValue.BooleanValue(false)
                layout.trueConstructor -> JvmValue.BooleanValue(true)
                else -> throw IllegalArgumentException("no JVM tag for constructor '${value.constructor.name}'")
            }
            is JvmDataLayout.NaturalData -> when (value.constructor.name) {
                layout.zeroConstructor -> JvmValue.Natural(BigInteger.ZERO)
                layout.successorConstructor -> JvmValue.NaturalSuccessor(lower(value.fields.single()))
                else -> throw IllegalArgumentException("no JVM natural constructor '${value.constructor.name}'")
            }
            is JvmDataLayout.IntegerData -> {
                val negative = when (value.constructor.name) {
                    layout.nonNegativeConstructor -> false
                    layout.negativeSuccessorConstructor -> true
                    else -> throw IllegalArgumentException("no JVM integer constructor '${value.constructor.name}'")
                }
                JvmValue.IntegerConstructor(lower(value.fields.single()), negativeSuccessor = negative)
            }
            is JvmDataLayout.Variant -> {
                val tag = layout.type.constructors.indexOfFirst { it.name == value.constructor.name }
                require(tag >= 0) { "no JVM variant tag for constructor '${value.constructor.name}'" }
                JvmValue.ConstructVariant(layout.type, tag, value.fields.map(::lower))
            }
            else -> throw IllegalArgumentException("no JVM layout for constructor '${value.constructor.name}'")
        }
        is MirValue.ConstructRecord -> when (val layout = layoutOf(value.type)) {
            JvmDataLayout.EmptyRecord -> JvmValue.UnitValue
            JvmDataLayout.NativeSize -> JvmValue.SizeFromNatural(lower(value.fields.single()))
            is JvmDataLayout.FixedWidthData -> JvmValue.FixedWidthFromExact(layout.kind, lower(value.fields.single()))
            is JvmDataLayout.NativeText -> JvmValue.PackText(layout, lower(value.fields.single()))
            is JvmDataLayout.SingleField, is JvmDataLayout.Product -> {
                val fields = value.fields.mapIndexed { slot, field ->
                    val operand = lower(field)
                    layout.fieldStorageAdapter(slot)?.adapt(operand) ?: operand
                }
                if (layout is JvmDataLayout.Product) JvmValue.ConstructRecord(layout.type, fields) else fields.single()
            }
            else -> throw IllegalArgumentException("expected a JVM record layout for '${value.type.classifier}'")
        }
        is MirValue.ReadField -> {
            val receiver = lower(value.receiver)
            when (val layout = layoutOf(value.receiverType)) {
                JvmDataLayout.NativeSize -> JvmValue.SizeToNatural(receiver)
                is JvmDataLayout.FixedWidthData -> JvmValue.FixedWidthToExact(layout.kind, receiver)
                is JvmDataLayout.NativeText -> JvmValue.TextUnits(layout, receiver)
                is JvmDataLayout.SingleField, is JvmDataLayout.Product -> {
                    val field = if (layout is JvmDataLayout.Product) JvmValue.ReadRecordField(receiver, value.slot) else receiver
                    layout.fieldStorageAdapter(value.slot)?.reverse()?.adapt(field) ?: field
                }
                else -> throw IllegalArgumentException("expected a JVM record receiver layout")
            }
        }
        is MirValue.ReadStableField -> JvmValue.ReadStableField(classSlots.getValue(value.owner), value.slot, lower(value.receiver))
        is MirValue.NominalUpcast -> JvmValue.NominalUpcast(
            classSlots.getValue(value.source), classSlots.getValue(value.target), lower(value.receiver),
        )
        is MirValue.SameRef -> JvmValue.ReferenceEquals(lower(value.left), lower(value.right))
        is MirValue.IsVariant -> when (val layout = layoutOf(value.type)) {
            is JvmDataLayout.BooleanData -> when (value.constructor) {
                layout.trueConstructor -> lower(value.value)
                layout.falseConstructor -> JvmValue.BooleanMatch(lower(value.value), JvmValue.BooleanValue(false), JvmValue.BooleanValue(true))
                else -> throw IllegalArgumentException("no JVM variant constructor '${value.constructor}'")
            }
            is JvmDataLayout.Variant -> {
                val type = layout.type
                val tag = type.constructors.indexOfFirst { it.name == value.constructor }
                require(tag >= 0) { "no JVM variant constructor '${value.constructor}'" }
                JvmValue.VariantMatch(type, lower(value.value), type.constructors.indices.map { JvmValue.BooleanValue(it == tag) })
            }
            else -> throw IllegalArgumentException("expected a JVM variant layout for '${value.type.classifier}'")
        }
        is MirValue.EmptyArray -> JvmValue.BuildArray(arrayType(value.type), emptyList(), null)
        is MirValue.PrependArray -> {
            val prefix = mutableListOf<JvmValue>()
            var tail: MirValue = value
            while (tail is MirValue.PrependArray) {
                prefix.add(lower(tail.head))
                tail = tail.tail
            }
            JvmValue.BuildArray(arrayType(value.type), prefix, if (tail is MirValue.EmptyArray) null else lower(tail))
        }
        is MirValue.ReadArray -> {
            val index = value.index
            val slot = if (index is MirValue.ReadField && layoutOf(index.receiverType) == JvmDataLayout.NativeSize) {
                lower(index.receiver)
            } else {
                JvmValue.SizeFromNatural(lower(index))
            }
            val erased = layoutOf(value.receiverType) as? JvmDataLayout.ErasedArray
            JvmValue.ReadArray(lower(value.receiver), slot, erased)
        }
        is MirValue.UpdateArray -> {
            val erased = layoutOf(value.type) as? JvmDataLayout.ErasedArray
            JvmValue.UpdateArray(lower(value.receiver), lower(value.index), lower(value.replacement), erased)
        }
        is MirValue.ArrayLength -> {
            require(layoutOf(value.type) == JvmDataLayout.NativeSize) { "JVM array length needs a native Size carrier" }
            val erased = layoutOf(value.receiverType) as? JvmDataLayout.ErasedArray
            JvmValue.ArrayLength(lower(value.receiver), erased)
        }
        is MirValue.Tabulate -> {
            require(layoutOf(value.lengthType) == JvmDataLayout.NativeSize) { "JVM tabulation needs a native Size carrier" }
            val layout = layoutOf(value.type) as? JvmDataLayout.ArrayLayout
                ?: throw IllegalArgumentException("expected a JVM array layout for '${value.type.classifier}'")
            JvmValue.Tabulate(layout, lower(value.length), lower(value.callback))
        }
        is MirValue.Call -> lowerCall(value.target, value.arguments, value.typeArguments, value.nominalInstantiations)
    }

    private fun lowerCall(
        target: Int, operands: List<MirValue>, typeArguments: Map<Int, MirResultType>,
        nominalInstantiations: Map<MirNominalType, MirNominalType>,
    ): JvmValue {
        val call = JvmValue.Call(methodFor(target), callArguments(target, operands, typeArguments, nominalInstantiations))
        return callResultAdapter(target, typeArguments, nominalInstantiations = nominalInstantiations)?.adapt(call) ?: call
    }

    fun callArguments(
        target: Int, operands: List<MirValue>, typeArguments: Map<Int, MirResultType>,
        nominalInstantiations: Map<MirNominalType, MirNominalType>? = null,
    ): List<JvmValue> {
        if (typeArguments.isEmpty() && nominalInstantiations.isNullOrEmpty()) return operands.map(::lower)
        val parameters = functionAt(target).parameterTypes
        return operands.mapIndexed { slot, operand ->
            val lowered = lower(operand)
            val adapter = parameters[slot].callArgumentAdapter(typeArguments, classSlots, layoutOf, nominalInstantiations) {
                (operand as? MirValue.BlockLocal)?.let { nominalLocalType(it.slot) }
            }
            adapter?.adapt(lowered) ?: lowered
        }
    }

    fun callResultAdapter(
        target: Int, typeArguments: Map<Int, MirResultType>, actualNominal: MirNominalType? = null,
        nominalInstantiations: Map<MirNominalType, MirNominalType>? = null,
    ): JvmValueAdaptation? =
        functionAt(target).returnType.callNormalResultAdapter(typeArguments, classSlots, layoutOf, actualNominal, nominalInstantiations)
}
