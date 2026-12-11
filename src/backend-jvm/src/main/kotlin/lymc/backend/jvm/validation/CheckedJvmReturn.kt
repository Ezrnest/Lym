package lymc.backend.jvm.validation

import lymc.backend.jvm.ir.JvmDataLayout
import lymc.backend.jvm.ir.JvmProgram
import lymc.backend.jvm.ir.JvmStaticMethod
import lymc.backend.jvm.ir.JvmTargetConfig
import lymc.backend.jvm.ir.canonicalValueLayout
import lymc.backend.jvm.ir.checkLayout
import lymc.backend.jvm.ir.linkage
import lymc.backend.jvm.ir.ordinaryJvmSignature
import lymc.mir.MirBuiltinScalars
import lymc.mir.MirConstructor
import lymc.mir.MirDataType
import lymc.mir.MirNominalLayout
import lymc.mir.MirNominalType
import lymc.mir.MirValueType
import lymc.translation.validation.CheckedMir
import lymc.translation.validation.CheckedPureBodies

/** The target result is bound to the exact MIR specialization and layout configuration. */
class CheckedJvmReturn private constructor(
    override val input: CheckedMir,
    override val target: JvmProgram,
    val config: JvmTargetConfig,
) : CheckedJvmExecutable {
    companion object {
        fun verify(
            input: CheckedMir, target: JvmProgram, config: JvmTargetConfig, roots: List<Int> = input.roots,
        ): CheckedJvmReturn = verify(input, target, config, roots, emptyList())

        internal fun verifyLibrary(input: CheckedMir, target: JvmProgram, config: JvmTargetConfig): CheckedJvmReturn =
            verify(input, target, config, input.roots, input.roots)

        private fun verify(
            input: CheckedMir, target: JvmProgram, config: JvmTargetConfig, roots: List<Int>, exported: List<Int>,
        ): CheckedJvmReturn {
            require((roots.isNotEmpty() || input.roots.isEmpty()) && input.roots.containsAll(roots)) {
                "JVM verification needs verified function roots"
            }
            val linkage = config.linkage(input.program, roots)
            checkJvmLinkage(target, linkage, input.bodies)
            val classSlots = input.program.layouts.withIndex().associate { it.value.nominal to it.index }
            checkJvmNominalLayouts(input.program, target, config, classSlots)
            checkSharedNominalFields(input.program, config, target.importIndices() + exported, input.publicClasses)
            verifyReturnExpressions(input.bodies, target, linkage.locals, config,
                linkage::method, linkage.pureImports, input.program.layouts, classSlots)
            return CheckedJvmReturn(input, target, config)
        }

        internal fun verifyReturnExpressions(
            input: CheckedPureBodies, target: JvmProgram, local: List<Int>, config: JvmTargetConfig,
            methodFor: (Int) -> JvmStaticMethod, external: List<Int>, nominalLayouts: List<MirNominalLayout>,
            classSlots: Map<MirNominalType, Int>,
        ) {
            val layouts = mutableMapOf<MirValueType, JvmDataLayout>()
            fun checkLayout(value: MirValueType): JvmDataLayout = layouts.getOrPut(value) {
                config.checkLayout(value, ::checkLayout, classSlots) { type, layout -> checkScalarLayout(input, type, layout) }
            }
            for (index in external) {
                val imported = config.ordinaryImports.getValue(index)
                val source = input.functionAt(index)
                val checkedLayout: (MirValueType) -> JvmDataLayout =
                    if (source.importedInterface) ({ config.canonicalValueLayout(it, classSlots) }) else ::checkLayout
                require(imported == source.ordinaryJvmSignature(methodFor(index), classSlots, checkedLayout)) {
                    "external JVM method changes the physical signature of '${source.name}'"
                }
            }
            for (index in local) {
                val source = input.functionAt(index)
                val emitted = target.localAt(index)
                require(emitted.sourceName == source.name && emitted.method == methodFor(index)) {
                    "JVM lowering changes the function identity for '${source.name}'"
                }
                val signature = source.ordinaryJvmSignature(methodFor(index), classSlots, ::checkLayout)
                val parameters = signature.parameters
                require(emitted.parameters.size == parameters.size) { "JVM lowering changes the entry arity" }
                for ((slot, type) in parameters.withIndex()) {
                    require(emitted.parameters[slot] == type) {
                        "JVM lowering changes the physical type of parameter ${slot + 1}"
                    }
                }
                require(emitted.result == signature.result) { "JVM lowering changes the physical result type" }
                require(emitted.exceptionLayout == null) { "JVM lowering adds an exception carrier to '${source.name}'" }
                val bridge = config.nativeBridges[index]
                require(emitted.nativeBridge === bridge) { "JVM lowering changes the selected native bridge for '${source.name}'" }
                if (bridge != null) {
                    bridge.requireSignature(emitted.physicalSignature(), source.name)
                    require(emitted.blocks.isEmpty()) { "JVM native bridge has a candidate body for '${source.name}'" }
                    continue
                }
                val controlFlow = input.controlFlowAt(index)
                if (controlFlow != null) {
                    CheckedJvmEffect.checkControlFlow(controlFlow, emitted, config, nominalLayouts, classSlots,
                        methodFor, input::functionAt, ::checkLayout)
                } else {
                    val returned = requireNotNull(emitted.returnExpression) {
                        "JVM entry block must return the checked expression for '${source.name}'"
                    }
                    val values = JvmValueVerification(::checkLayout, methodFor,
                        classSlots = classSlots, functionAt = input::functionAt) { loop, body ->
                        CheckedJvmEffect.checkLoopRegion(loop, body, source.typeBinders, config, nominalLayouts, classSlots,
                            methodFor, input::functionAt, ::checkLayout)
                    }
                    values.check(checkNotNull(source.returnExpression), returned)
                }
            }
        }

        private fun checkScalarLayout(input: CheckedPureBodies, type: MirDataType, layout: JvmDataLayout) {
            val constructors = requireNotNull(input.scalarConstructorsOf(type)) {
                "scalar JVM layout requires all constructor fields in the runtime representation of '${type.classifier}'"
            }.toSet()
            val expected = when (layout) {
                JvmDataLayout.UnitData -> setOf(MirConstructor(MirBuiltinScalars.unitConstructor))
                is JvmDataLayout.BooleanData -> {
                    require(layout.falseConstructor != layout.trueConstructor) { "Boolean layout aliases its constructor tags" }
                    setOf(MirConstructor(layout.falseConstructor), MirConstructor(layout.trueConstructor))
                }
                is JvmDataLayout.NaturalData -> {
                    require(layout.zeroConstructor != layout.successorConstructor) { "natural layout aliases zero and successor" }
                    setOf(MirConstructor(layout.zeroConstructor), MirConstructor(layout.successorConstructor, listOf(type)))
                }
                is JvmDataLayout.IntegerData -> {
                    val payload = listOf(MirBuiltinScalars.naturalType)
                    setOf(MirConstructor(layout.nonNegativeConstructor, payload), MirConstructor(layout.negativeSuccessorConstructor, payload))
                }
                else -> throw IllegalArgumentException("expected a scalar JVM layout")
            }
            require(constructors == expected) { "JVM layout does not match the checked constructors of '${type.classifier}'" }
        }
    }
}
