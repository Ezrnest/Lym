package lymc.backend.jvm.validation

import lymc.backend.jvm.ir.JvmDataLayout
import lymc.backend.jvm.ir.JvmFunction
import lymc.backend.jvm.ir.JvmStaticMethod
import lymc.backend.jvm.ir.JvmValue
import lymc.backend.jvm.ir.JvmValueAdaptation
import lymc.backend.jvm.ir.JvmValueType
import lymc.backend.jvm.ir.callArgumentAdapter
import lymc.backend.jvm.ir.callNormalResultAdapter
import lymc.backend.jvm.ir.fieldStorageAdapter
import lymc.backend.jvm.ir.jvmResultCarrier
import lymc.backend.jvm.ir.jvmType
import lymc.mir.MirBuiltinScalars
import lymc.mir.MirConstructor
import lymc.mir.MirFunction
import lymc.mir.MirNominalType
import lymc.mir.MirResultType
import lymc.mir.MirValue
import lymc.mir.MirValueType

/** Compare a target value with checked MIR using the enclosing body's slot and layout rules. */
internal class JvmValueVerification(
    private val checkLayout: (MirValueType) -> JvmDataLayout,
    private val methodFor: (Int) -> JvmStaticMethod,
    private val entryParameterOrdinals: Map<Int, Int> = emptyMap(),
    private val classSlots: Map<MirNominalType, Int> = emptyMap(),
    private val functionAt: (Int) -> MirFunction = { error("a JVM parent constructor argument cannot call a worker") },
    private val nominalLocalType: (Int) -> MirNominalType? = { null },
    private val checkLoopRegion: (MirValue.While, JvmFunction) -> Unit = { _, _ ->
        error("loop region requires an enclosing JVM body")
    },
) {
    fun check(source: MirValue, target: JvmValue, context: String? = null) {
        fun diagnostic(reason: String): String =
            if (context == null) reason else "$context (${reason.removePrefix("JVM lowering ")})"
        fun operand(expected: MirValue, actual: JvmValue) = check(expected, actual, context)

        when (source) {
            is MirValue.Parameter -> require(target is JvmValue.Parameter && target.slot == source.slot) {
                diagnostic("JVM lowering changes the returned operand")
            }
            is MirValue.Local -> require(target is JvmValue.Local && target.slot == source.slot) {
                diagnostic("JVM lowering changes the local operand")
            }
            is MirValue.BlockLocal -> {
                val parameter = entryParameterOrdinals[source.slot]
                val matches = if (parameter == null) {
                    target is JvmValue.Local && target.slot == source.slot
                } else {
                    target is JvmValue.Parameter && target.slot == parameter
                }
                require(matches) { diagnostic("JVM lowering changes the local operand") }
            }
            is MirValue.Unreachable -> require(target is JvmValue.Unreachable && target.type == checkLayout(source.type).type) {
                diagnostic("JVM lowering changes the unreachable value or its physical type")
            }
            is MirValue.Let -> {
                require(target is JvmValue.Let && target.type == source.type.jvmType(classSlots, checkLayout)) {
                    diagnostic("JVM lowering drops or changes a local binding")
                }
                operand(source.initializer, target.initializer)
                operand(source.body, target.body)
            }
            is MirValue.While -> {
                require(target is JvmValue.Region && target.arguments.size == source.captures.size) {
                    diagnostic("JVM lowering changes the loop expression region")
                }
                for ((capture, argument) in source.captures.zip(target.arguments)) operand(capture.operand, argument)
                checkLoopRegion(source, target.body)
            }
            is MirValue.Lambda -> {
                require(target is JvmValue.Lambda && target.type == checkLayout(source.type).type) {
                    diagnostic("JVM lowering changes the closure signature")
                }
                operand(source.body, target.body)
            }
            is MirValue.Invoke -> {
                require(target is JvmValue.Invoke && target.type == checkLayout(source.type).type &&
                    target.steps == source.steps && target.arguments.size == source.arguments.size) {
                    diagnostic("JVM lowering changes the function application")
                }
                operand(source.function, target.function)
                for ((expected, actual) in source.arguments.zip(target.arguments)) operand(expected, actual)
            }
            is MirValue.Match -> {
                val layout = checkLayout(source.subjectType)
                val _ = source.result.jvmType(classSlots, checkLayout)
                fun checkCase(constructor: MirConstructor, emitted: JvmValue) {
                    val case = requireNotNull(source.cases.singleOrNull { it.constructor.name == constructor.name }) {
                        "JVM match is missing a checked constructor case"
                    }
                    require(case.constructor == constructor) { "JVM match changes the constructor field types" }
                    operand(case.body, emitted)
                }
                when (layout) {
                    is JvmDataLayout.BooleanData -> {
                        require(target is JvmValue.BooleanMatch && source.cases.size == 2) { diagnostic("JVM lowering changes the Boolean match") }
                        operand(source.subject, target.subject)
                        checkCase(MirConstructor(layout.trueConstructor), target.whenTrue)
                        checkCase(MirConstructor(layout.falseConstructor), target.whenFalse)
                    }
                    is JvmDataLayout.NaturalData -> {
                        require(target is JvmValue.NaturalMatch && source.cases.size == 2) { diagnostic("JVM lowering changes the natural match") }
                        operand(source.subject, target.subject)
                        checkCase(MirConstructor(layout.zeroConstructor), target.zero)
                        checkCase(MirConstructor(layout.successorConstructor, listOf(source.subjectType)), target.successor)
                    }
                    is JvmDataLayout.IntegerData -> {
                        require(target is JvmValue.IntegerMatch && source.cases.size == 2) { diagnostic("JVM lowering changes the integer match") }
                        operand(source.subject, target.subject)
                        val payload = listOf(MirBuiltinScalars.naturalType)
                        checkCase(MirConstructor(layout.nonNegativeConstructor, payload), target.nonNegative)
                        checkCase(MirConstructor(layout.negativeSuccessorConstructor, payload), target.negativeSuccessor)
                    }
                    is JvmDataLayout.Record -> {
                        val record = checkNotNull(source.subjectType.record)
                        require(target is JvmValue.RecordMatch && source.cases.size == 1 &&
                            target.layout == layout) { diagnostic("JVM lowering changes the record match") }
                        operand(source.subject, target.subject)
                        checkCase(record.constructor, target.body)
                    }
                    is JvmDataLayout.Variant -> {
                        val constructors = checkNotNull(source.subjectType.variantConstructors())
                        require(target is JvmValue.VariantMatch && target.type == layout.type &&
                            target.cases.size == constructors.size) { diagnostic("JVM lowering changes the variant match") }
                        operand(source.subject, target.subject)
                        for ((constructor, body) in constructors.zip(target.cases)) checkCase(constructor, body)
                    }
                    else -> throw IllegalArgumentException("missing JVM case layout")
                }
            }
            MirValue.ErasedOperand -> require(target == JvmValue.UnitValue) { diagnostic("JVM lowering changes an erased operand") }
            is MirValue.Natural -> {
                require(target is JvmValue.Natural && target.value == source.value &&
                    checkLayout(source.type) is JvmDataLayout.NaturalData) { diagnostic("JVM lowering changes a natural literal") }
            }
            is MirValue.Text -> {
                require(target is JvmValue.Text && target.value == source.value &&
                    checkLayout(MirBuiltinScalars.textType) is JvmDataLayout.NativeText) {
                    diagnostic("JVM lowering changes a UTF-16 literal")
                }
            }
            is MirValue.Float64 -> {
                require(target is JvmValue.Float64 && target.bits == source.bits &&
                    checkLayout(MirBuiltinScalars.float64Type) == JvmDataLayout.Float64Data) {
                    diagnostic("JVM lowering changes a Float64 literal")
                }
            }
            is MirValue.Intrinsic -> {
                require(target is JvmValue.Intrinsic && target.operation == source.operation &&
                    target.operands.size == source.operands.size) { diagnostic("JVM lowering changes the intrinsic operation") }
                require(target.type == source.operation.jvmResultCarrier(source.type, checkLayout)) {
                    diagnostic("JVM lowering changes the checked layout for '${source.operation.id}'")
                }
                for ((expected, actual) in source.operands.zip(target.operands)) operand(expected, actual)
            }
            is MirValue.Constructor -> {
                when (val layout = checkLayout(source.type)) {
                    JvmDataLayout.UnitData -> require(target == JvmValue.UnitValue &&
                        source.constructor == MirConstructor(MirBuiltinScalars.unitConstructor)) {
                        diagnostic("JVM lowering changes the checked Unit constructor")
                    }
                    is JvmDataLayout.BooleanData -> {
                        val name = (target as? JvmValue.BooleanValue)?.let {
                            if (it.value) layout.trueConstructor else layout.falseConstructor
                        }
                        require(source.constructor.name == name && source.constructor.fields.isEmpty()) {
                            diagnostic("JVM lowering changes a constructor tag")
                        }
                    }
                    is JvmDataLayout.NaturalData -> when (source.constructor.name) {
                        layout.zeroConstructor -> require(target is JvmValue.Natural && target.value.signum() == 0 &&
                            source.constructor.fields.isEmpty()) { diagnostic("JVM lowering changes the natural zero constructor") }
                        layout.successorConstructor -> {
                            require(target is JvmValue.NaturalSuccessor && source.constructor.fields == listOf(source.type)) {
                                diagnostic("JVM lowering changes the natural successor construction")
                            }
                            operand(source.fields.single(), target.operand)
                        }
                        else -> throw IllegalArgumentException("unknown natural constructor '${source.constructor.name}'")
                    }
                    is JvmDataLayout.IntegerData -> {
                        require(target is JvmValue.IntegerConstructor && source.constructor.fields == listOf(MirBuiltinScalars.naturalType)) {
                            diagnostic("JVM lowering changes the integer constructor payload")
                        }
                        val expected = if (target.negativeSuccessor) layout.negativeSuccessorConstructor else layout.nonNegativeConstructor
                        require(source.constructor.name == expected) { diagnostic("JVM lowering changes the integer constructor tag") }
                        operand(source.fields.single(), target.operand)
                    }
                    is JvmDataLayout.Variant -> {
                        val constructors = checkNotNull(source.type.variantConstructors())
                        require(target is JvmValue.ConstructVariant && target.type == layout.type &&
                            constructors.getOrNull(target.tag) == source.constructor && target.fields.size == source.fields.size) {
                            diagnostic("JVM lowering changes a variant constructor tag or fields")
                        }
                        for ((expected, actual) in source.fields.zip(target.fields)) {
                            operand(expected, actual)
                        }
                    }
                    else -> throw IllegalArgumentException("missing JVM constructor layout")
                }
            }
            is MirValue.ConstructRecord -> when (val layout = checkLayout(source.type)) {
                JvmDataLayout.EmptyRecord -> require(target == JvmValue.UnitValue && source.fields.isEmpty()) {
                    diagnostic("JVM lowering changes the empty record carrier")
                }
                JvmDataLayout.NativeSize -> {
                    require(target is JvmValue.SizeFromNatural) { diagnostic("JVM lowering omits the native Size capacity check") }
                    operand(source.fields.single(), target.operand)
                }
                is JvmDataLayout.FixedWidthData -> {
                    require(target is JvmValue.FixedWidthFromExact && target.kind == layout.kind) {
                        diagnostic("JVM lowering changes the fixed-width constructor")
                    }
                    operand(source.fields.single(), target.operand)
                }
                is JvmDataLayout.NativeText -> {
                    require(target is JvmValue.PackText && target.layout == layout) {
                        diagnostic("JVM lowering changes the UTF-16 record constructor or code unit layout")
                    }
                    operand(source.fields.single(), target.units)
                }
                is JvmDataLayout.SingleField, is JvmDataLayout.Product -> {
                    val fields = if (layout is JvmDataLayout.Product) {
                        require(target is JvmValue.ConstructRecord && target.type == layout.type &&
                            target.fields.size == source.fields.size) { diagnostic("JVM lowering changes the record construction") }
                        target.fields
                    } else listOf(target)
                    for ((slot, expected) in source.fields.withIndex()) {
                        val actual = fields[slot]
                        val value = layout.fieldStorageAdapter(slot)?.operand(actual) {
                            diagnostic("JVM lowering changes the record constructor's field adapter")
                        } ?: actual
                        operand(expected, value)
                    }
                }
                else -> throw IllegalArgumentException("missing JVM record layout")
            }
            is MirValue.ReadField -> {
                val receiver = when (val layout = checkLayout(source.receiverType)) {
                    JvmDataLayout.NativeSize -> requireNotNull((target as? JvmValue.SizeToNatural)?.operand) {
                        diagnostic("JVM lowering changes the Size projection")
                    }
                    is JvmDataLayout.FixedWidthData -> {
                        require(target is JvmValue.FixedWidthToExact && target.kind == layout.kind && source.slot == 0) {
                            diagnostic("JVM lowering changes the fixed-width projection")
                        }
                        target.operand
                    }
                    is JvmDataLayout.NativeText -> {
                        require(target is JvmValue.TextUnits && target.layout == layout && source.slot == 0) {
                            diagnostic("JVM lowering changes the UTF-16 code unit projection")
                        }
                        target.text
                    }
                    is JvmDataLayout.SingleField, is JvmDataLayout.Product -> {
                        val field = layout.fieldStorageAdapter(source.slot)?.reverse()?.operand(target) {
                            diagnostic("JVM lowering changes the projected record field adapter")
                        } ?: target
                        if (layout is JvmDataLayout.Product) {
                            require(field is JvmValue.ReadRecordField && field.slot == source.slot) {
                                diagnostic("JVM lowering changes the projected record field")
                            }
                            field.receiver
                        } else {
                            field
                        }
                    }
                    else -> throw IllegalArgumentException("missing JVM receiver layout")
                }
                operand(source.receiver, receiver)
            }
            is MirValue.ReadStableField -> {
                require(target is JvmValue.ReadStableField && target.layout == classSlots.getValue(source.owner) &&
                    target.slot == source.slot) { diagnostic("JVM lowering changes the projected stable field") }
                operand(source.receiver, target.receiver)
            }
            is MirValue.NominalUpcast -> {
                require(target is JvmValue.NominalUpcast && target.sourceLayout == classSlots.getValue(source.source) &&
                    target.targetLayout == classSlots.getValue(source.target)) {
                    diagnostic("JVM lowering changes the nominal upcast layouts")
                }
                operand(source.receiver, target.receiver)
            }
            is MirValue.SameRef -> {
                require(target is JvmValue.ReferenceEquals) { diagnostic("JVM lowering changes the reference identity comparison") }
                operand(source.left, target.left)
                operand(source.right, target.right)
            }
            is MirValue.IsVariant -> when (val layout = checkLayout(source.type)) {
                is JvmDataLayout.BooleanData -> {
                    val actual = when (source.constructor) {
                        layout.trueConstructor -> target
                        layout.falseConstructor -> {
                            require(target is JvmValue.BooleanMatch && target.whenTrue == JvmValue.BooleanValue(false) &&
                                target.whenFalse == JvmValue.BooleanValue(true)) {
                                diagnostic("JVM lowering changes the tested variant tag")
                            }
                            target.subject
                        }
                        else -> throw IllegalArgumentException(diagnostic("JVM lowering changes the tested variant tag"))
                    }
                    operand(source.value, actual)
                }
                is JvmDataLayout.Variant -> {
                    val constructors = layout.type.constructors
                    require(target is JvmValue.VariantMatch && target.type == layout.type &&
                        target.cases.size == constructors.size && constructors.any { it.name == source.constructor }) {
                        diagnostic("JVM lowering changes the tested variant tag or layout")
                    }
                    for ((constructor, actual) in constructors.zip(target.cases)) {
                        require(actual == JvmValue.BooleanValue(constructor.name == source.constructor)) {
                            diagnostic("JVM lowering changes the tested variant tag")
                        }
                    }
                    operand(source.value, target.subject)
                }
                else -> throw IllegalArgumentException(diagnostic("JVM lowering changes the tested variant layout"))
            }
            is MirValue.EmptyArray -> {
                require(target is JvmValue.BuildArray && target.type == checkLayout(source.type).type &&
                    target.elements.isEmpty() && target.tail == null) { diagnostic("JVM lowering changes the empty array") }
            }
            is MirValue.PrependArray -> {
                require(target is JvmValue.BuildArray && target.type == checkLayout(source.type).type &&
                    target.elements.isNotEmpty()) { diagnostic("JVM lowering changes the array construction") }
                var tail: MirValue = source
                for (element in target.elements) {
                    require(tail is MirValue.PrependArray) { diagnostic("JVM lowering adds an array element") }
                    operand(tail.head, element)
                    tail = tail.tail
                }
                if (target.tail == null) {
                    require(tail is MirValue.EmptyArray) { diagnostic("JVM lowering drops the array tail") }
                } else {
                    operand(tail, target.tail)
                }
            }
            is MirValue.ReadArray -> {
                val erased = checkLayout(source.receiverType) as? JvmDataLayout.ErasedArray
                require(checkLayout(source.indexType) is JvmDataLayout.NaturalData) { "JVM array index needs a natural layout" }
                require(target is JvmValue.ReadArray && target.erasedLayout == erased) {
                    diagnostic("JVM lowering changes the array read")
                }
                operand(source.receiver, target.receiver)
                val index = source.index
                if (index is MirValue.ReadField && checkLayout(index.receiverType) == JvmDataLayout.NativeSize) {
                    require(index.slot == 0) { "JVM array index changes the Size projection" }
                    operand(index.receiver, target.index)
                } else {
                    require(target.index is JvmValue.SizeFromNatural) { diagnostic("JVM lowering changes conversion of the array index") }
                    operand(index, target.index.operand)
                }
            }
            is MirValue.UpdateArray -> {
                val erased = checkLayout(source.type) as? JvmDataLayout.ErasedArray
                require(checkLayout(source.indexType) is JvmDataLayout.NaturalData && target is JvmValue.UpdateArray &&
                    target.erasedLayout == erased) {
                    diagnostic("JVM lowering changes the persistent array update")
                }
                operand(source.receiver, target.receiver)
                operand(source.index, target.index)
                operand(source.replacement, target.replacement)
            }
            is MirValue.ArrayLength -> {
                val erased = checkLayout(source.receiverType) as? JvmDataLayout.ErasedArray
                require(checkLayout(source.type) == JvmDataLayout.NativeSize && target is JvmValue.ArrayLength &&
                    target.erasedLayout == erased) {
                    diagnostic("JVM lowering changes the array length operation")
                }
                operand(source.receiver, target.receiver)
            }
            is MirValue.Tabulate -> {
                val _ = checkLayout(source.callable)
                require(checkLayout(source.lengthType) == JvmDataLayout.NativeSize &&
                    target is JvmValue.Tabulate && target.layout == checkLayout(source.type)) {
                    diagnostic("JVM lowering changes the array tabulation")
                }
                operand(source.length, target.length)
                operand(source.callback, target.callback)
            }
            is MirValue.Call -> checkCall(source, target, methodFor(source.target), context)
        }
    }

    fun checkCall(source: MirValue.Call, target: JvmValue, method: JvmStaticMethod, context: String?) {
        val adapter = callResultAdapter(source.target, source.typeArguments, nominalInstantiations = source.nominalInstantiations)
        val call = adapter?.operand(target) {
            "JVM lowering changes the erased call result adapter" + context?.let { " ($it)" }.orEmpty()
        } ?: target
        require(call is JvmValue.Call && call.method == method) {
            "JVM lowering changes a call target" + context?.let { " ($it)" }.orEmpty()
        }
        checkCallArguments(source.target, source.arguments, call.arguments, source.typeArguments, context, source.nominalInstantiations)
    }

    fun checkCallArguments(
        function: Int, source: List<MirValue>, target: List<JvmValue>, typeArguments: Map<Int, MirResultType>,
        context: String? = null,
        nominalInstantiations: Map<MirNominalType, MirNominalType>? = null,
    ) {
        require(source.size == target.size) { "JVM lowering changes the call arity${context?.let { " ($it)" }.orEmpty()}" }
        val parameters = if (typeArguments.isEmpty() && nominalInstantiations.isNullOrEmpty()) null else functionAt(function).parameterTypes
        for ((slot, expected) in source.withIndex()) {
            val actual = target[slot]
            val adapter = parameters?.get(slot)?.callArgumentAdapter(typeArguments, classSlots, checkLayout, nominalInstantiations) {
                (expected as? MirValue.BlockLocal)?.let { nominalLocalType(it.slot) }
            }
            val adapted = adapter?.operand(actual) {
                "JVM lowering changes the erased call argument adapter at slot ${slot + 1}"
            } ?: actual
            check(expected, adapted, context)
        }
    }

    fun callResultAdapter(
        function: Int, typeArguments: Map<Int, MirResultType>, actualNominal: MirNominalType? = null,
        nominalInstantiations: Map<MirNominalType, MirNominalType>? = null,
    ): JvmValueAdaptation? =
        functionAt(function).returnType.callNormalResultAdapter(typeArguments, classSlots, checkLayout, actualNominal, nominalInstantiations)

    private inline fun JvmValueAdaptation.operand(target: JvmValue, message: () -> String): JvmValue = when {
        this is JvmValueAdaptation.Callable || this is JvmValueAdaptation.Proof -> {
            require(target is JvmValue.Adapt && target.adaptation == this, message)
            target.value
        }
        this is JvmValueAdaptation.VariantReference -> {
            require(target is JvmValue.VariantReference && target.from == from && target.to == to, message)
            target.value
        }
        this is JvmValueAdaptation.NominalReference -> {
            require(target is JvmValue.FromErased && target.to == to, message)
            val erased = target.value
            require(erased is JvmValue.ToErased && erased.from == from, message)
            erased.value
        }
        to == JvmValueType.Erased -> {
            require(target is JvmValue.ToErased && target.from == from, message)
            target.value
        }
        from == JvmValueType.Erased -> {
            require(target is JvmValue.FromErased && target.to == to, message)
            target.value
        }
        else -> error("missing JVM adaptation rule")
    }
}
