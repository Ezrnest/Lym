package lymc.core



class CoreRecursor internal constructor(
    val declaration: LDeclaration,
    val inductiveName: LName,
    val parameterCount: Int,
    val indexCount: Int,
    blockInductiveNames: List<LName>,
    constructorCases: List<CoreRecursorCase>,
    val motiveLevelParameter: Int?,
    val motivePolicy: CoreRecursorMotivePolicy,
    internal val nestedSpines: List<CoreNestedSpine> = emptyList(),
) {
    val blockInductiveNames: List<LName> = java.util.List.copyOf(blockInductiveNames)
    val constructorCases: List<CoreRecursorCase> = java.util.List.copyOf(constructorCases)

    val recursorName: LName
        get() = declaration.name

    val universeParameters: List<Int>
        get() = declaration.universeParameters

    val fixedArgumentCount: Int
        get() = targetArgumentOffset + 1

    val motiveArgumentOffset: Int
        get() = parameterCount

    val caseArgumentOffset: Int
        get() = motiveArgumentOffset + blockInductiveNames.size + nestedSpines.size

    val indexArgumentOffset: Int
        get() = caseArgumentOffset + constructorCases.size + 2 * nestedSpines.size

    val targetArgumentOffset: Int
        get() = indexArgumentOffset + indexCount

    /** Checked eliminators used by reduction on the nested fields, in motive order. */
    val traversalRecursors: List<LName> = if (nestedSpines.isEmpty()) emptyList()
        else java.util.List.copyOf(nestedSpines.map { it.recursorName })

    /** Extra motive domains for nested fields, using the levels of this recursor instance. */
    fun inductionContainers(levels: List<CoreLevel>): List<LymTerm.Const> =
        nestedSpines.map { it.instantiateLevels(universeParameters, levels).head }

    /** Cases in proof elimination order, including the empty and nonempty container cases. */
    fun inductionCases(): List<CoreRecursorCase> = constructorCases + nestedSpines.flatMapIndexed { index, spine ->
        listOf(
            CoreRecursorCase(spine.head.name, spine.empty, 0, emptyList()),
            CoreRecursorCase(spine.head.name, spine.cons, 2, listOf(
                CoreRecursiveField(0, 1, inductiveName, emptyList()),
                CoreRecursiveField(1, 2, spine.head.name, emptyList(), nestedSpineIndex = index),
            )),
        )
    }

    private val constructorCaseIndexByName: Map<LName, Int> =
        LinkedHashMap<LName, Int>(this.constructorCases.size).also { indices ->
            for (index in this.constructorCases.indices) {
                indices[this.constructorCases[index].constructorName] = index
            }
        }

    internal fun constructorCaseIndex(constructorName: LName): Int? =
        constructorCaseIndexByName[constructorName]
}

enum class CoreRecursorMotivePolicy {
    PROP_ONLY,
    LARGE,
}

data class CoreRecursorCase(
    val inductiveName: LName,
    val constructorName: LName,
    val fieldCount: Int,
    val recursiveFields: List<CoreRecursiveField>,
) {
    private val recursiveFieldsByOffset: Map<Int, CoreRecursiveField> =
        LinkedHashMap<Int, CoreRecursiveField>(recursiveFields.size).also { fields ->
            for (field in recursiveFields) {
                fields[field.fieldOffset] = field
            }
        }

    internal fun recursiveFieldAt(fieldOffset: Int): CoreRecursiveField? =
        recursiveFieldsByOffset[fieldOffset]
}

data class CoreRecursiveField(
    val fieldOffset: Int,
    val constructorPrefixSize: Int,
    val inductiveName: LName,
    val indexTerms: List<LymTerm>,
    val higherOrderBinders: List<CoreBinding> = emptyList(),
    val nestedSpineIndex: Int? = null,
)

internal data class HeadReduction(
    val term: LymTerm,
    val unfolding: UnfoldingGuard,
)


internal object LymInductionRecursion {
    private const val RECURSOR_NAME_SUFFIX = ".rec"
    private const val NESTED_RECURSOR_NAME_SUFFIX = ".nestedRec"

    fun isRecursorCandidate(name: String): Boolean =
        name.length > RECURSOR_NAME_SUFFIX.length && name.endsWith(RECURSOR_NAME_SUFFIX) ||
            name.length > NESTED_RECURSOR_NAME_SUFFIX.length && name.endsWith(NESTED_RECURSOR_NAME_SUFFIX)

    fun reduceRecursorAfterTargetWhnf(
        head: LymTerm.Const,
        arguments: List<LymTerm>,
        unfolding: UnfoldingGuard,
        target: LymTerm,
        targetWhnf: LymTerm,
        targetSpine: LymTermSpine,
        recursor: CoreRecursor,
    ): HeadReduction? {
        val constructorName = targetSpine.head.headConst()
            ?: return reduceRecursorTargetHead(head, arguments, unfolding, target, targetWhnf, recursor)
        val constructorCaseIndex = recursor.constructorCaseIndex(constructorName)
            ?: return reduceRecursorTargetHead(head, arguments, unfolding, target, targetWhnf, recursor)

        val constructorCase = recursor.constructorCases[constructorCaseIndex]
        val constructorArgumentCount = recursor.parameterCount + constructorCase.fieldCount
        if (targetSpine.arguments.size < constructorArgumentCount) return null

        val caseArgument = arguments[recursor.caseArgumentOffset + constructorCaseIndex]
        val extraArguments = arguments.subList(recursor.fixedArgumentCount, arguments.size)
        // The ordinary iota step followed by the case's beta steps selects
        // this exact constructor argument. Keep the constructor fields lazy.
        val selectedField = directCaseField(constructorCase, caseArgument)
        if (selectedField != null) {
            return HeadReduction(targetSpine.arguments[recursor.parameterCount + selectedField].apps(extraArguments),
                unfolding)
        }

        val fixedArguments = arguments.subList(0, recursor.fixedArgumentCount)
        val constructorArguments = targetSpine.arguments.subList(0, constructorArgumentCount)
        val prefix = fixedArguments.subList(0, recursor.indexArgumentOffset)
        var result = caseArgument
        forEachCaseArgument(head, prefix, recursor, constructorCase, constructorArguments) { argument, _ ->
            result = result.app(argument)
        }
        return HeadReduction(
            term = result.apps(extraArguments),
            unfolding = unfolding,
        )
    }

    /** Field offset selected by a checked case consisting only of its field binders. */
    fun directCaseField(case: CoreRecursorCase, branch: LymTerm): Int? {
        if (case.fieldCount == 0 || case.recursiveFields.isNotEmpty()) return null
        var body = branch
        repeat(case.fieldCount) { body = (body as? LymTerm.Lam)?.body ?: return null }
        val index = (body as? LymTerm.BVar)?.index ?: return null
        return if (index < case.fieldCount) case.fieldCount - index - 1 else null
    }

    /** Yield constructor fields interleaved with their recursive hypotheses in case telescope order. */
    inline fun forEachCaseArgument(
        head: LymTerm.Const,
        prefix: List<LymTerm>,
        recursor: CoreRecursor,
        constructorCase: CoreRecursorCase,
        constructorArguments: List<LymTerm>,
        visit: (term: LymTerm, hypothesis: Boolean) -> Unit,
    ) {
        for (fieldOffset in 0 until constructorCase.fieldCount) {
            val field = constructorArguments[recursor.parameterCount + fieldOffset]
            visit(field, false)
            val recursiveField = constructorCase.recursiveFieldAt(fieldOffset) ?: continue
            val previousConstructorArguments = constructorArguments.subList(0, recursiveField.constructorPrefixSize)
            visit(
                buildRecursiveEvidence(
                    head = head,
                    recursor = recursor,
                    prefix = prefix,
                    field = field,
                    recursiveField = recursiveField,
                    previousConstructorArguments = previousConstructorArguments,
                    depth = 0,
                    higherOrderArguments = emptyList(),
                ),
                true,
            )
        }
    }

    private fun reduceRecursorTargetHead(
        head: LymTerm.Const,
        arguments: List<LymTerm>,
        unfolding: UnfoldingGuard,
        target: LymTerm,
        targetWhnf: LymTerm,
        recursor: CoreRecursor,
    ): HeadReduction? =
        if (targetWhnf != target) {
            val updatedArguments = arguments.toMutableList()
            updatedArguments[recursor.targetArgumentOffset] = targetWhnf
            HeadReduction(
                term = head.apps(updatedArguments),
                unfolding = unfolding,
            )
        } else {
            null
        }

    private fun buildRecursiveEvidence(
        head: LymTerm.Const,
        recursor: CoreRecursor,
        prefix: List<LymTerm>,
        field: LymTerm,
        recursiveField: CoreRecursiveField,
        previousConstructorArguments: List<LymTerm>,
        depth: Int,
        higherOrderArguments: List<LymTerm>,
    ): LymTerm {
        val universeParameters = recursor.universeParameters
        recursiveField.nestedSpineIndex?.let { return nestedEvidence(head, prefix, recursor, it, field) }
        if (higherOrderArguments.size == recursiveField.higherOrderBinders.size) {
            val substitutions = ArrayList<LymTerm>(previousConstructorArguments.size + higherOrderArguments.size)
            for (argument in previousConstructorArguments) {
                substitutions += argument.shift(depth)
            }
            substitutions += higherOrderArguments
            val recursiveIndices = ArrayList<LymTerm>(recursiveField.indexTerms.size)
            for (indexTerm in recursiveField.indexTerms) {
                recursiveIndices += indexTerm.substituteLevelParams(universeParameters, head.levels).substituteTelescope(substitutions)
            }
            val recursiveTarget = field.shift(depth).apps(higherOrderArguments)
            val recursiveRecursor = if (recursiveField.inductiveName == recursor.inductiveName) head
                else LymTerm.Const(recursiveField.inductiveName.child("rec"), head.levels)
            val recursiveArguments = ArrayList<LymTerm>(prefix.size + recursiveIndices.size + 1)
            for (argument in prefix) {
                recursiveArguments += argument.shift(depth)
            }
            recursiveArguments += recursiveIndices
            recursiveArguments += recursiveTarget
            return recursiveRecursor.apps(recursiveArguments)
        }

        val binder = recursiveField.higherOrderBinders[higherOrderArguments.size]
        val substitutions = ArrayList<LymTerm>(previousConstructorArguments.size + higherOrderArguments.size)
        for (argument in previousConstructorArguments) {
            substitutions += argument.shift(depth)
        }
        substitutions += higherOrderArguments
        val domain = binder.type.substituteLevelParams(universeParameters, head.levels).substituteTelescope(substitutions)
        val shiftedHigherOrderArguments = ArrayList<LymTerm>(higherOrderArguments.size + 1)
        for (argument in higherOrderArguments) {
            shiftedHigherOrderArguments += argument.shift(1)
        }
        val bound = LymTerm.BVar(0, binder.safeName("arg${higherOrderArguments.size}"))
        shiftedHigherOrderArguments += bound
        val body = buildRecursiveEvidence(
            head = head,
            recursor = recursor,
            prefix = prefix,
            field = field,
            recursiveField = recursiveField,
            previousConstructorArguments = previousConstructorArguments,
            depth = depth + 1,
            higherOrderArguments = shiftedHigherOrderArguments,
        )
        return LymTerm.Lam(binder.safeName("arg${higherOrderArguments.size}"), domain, body)
    }

    private fun nestedEvidence(
        head: LymTerm.Const, prefix: List<LymTerm>, recursor: CoreRecursor, index: Int, field: LymTerm,
    ): LymTerm {
        val spine = recursor.nestedSpines[index].instantiateLevels(recursor.universeParameters, head.levels)
        val motiveLevel = recursor.motiveLevelParameter?.let { head.levels.last() } ?: PROP_SORT_LEVEL
        val familyLevels = if (recursor.motiveLevelParameter == null) head.levels else head.levels.dropLast(1)
        val element = LymTerm.Const(recursor.inductiveName, familyLevels).apps(prefix.take(recursor.parameterCount))
        val listType = spine.typeOf(element)
        val motive = prefix[recursor.motiveArgumentOffset + recursor.blockInductiveNames.size + index]
        val minorStart = recursor.caseArgumentOffset + recursor.constructorCases.size + 2 * index
        val empty = prefix[minorStart]
        val combine = prefix[minorStart + 1]

        // The container's recursion visits the actual tail. The nested recursion visits its actual head.
        val child = bound(2)
        val childEvidence = head.apps(prefix.map { it.shift(3) } + child)
        val cons = LymTerm.Lam("child", element, LymTerm.Lam("rest", listType.shift(1),
            LymTerm.Lam("restEvidence", motive.shift(2).app(bound(0)),
                combine.shift(3).apps(listOf(child, childEvidence, bound(1), bound(0))))))
        val cases = if (spine.emptyFirst) listOf(empty, cons) else listOf(cons, empty)
        val traversal = LymTerm.Const(spine.recursorName, spine.head.levels + motiveLevel)
        return traversal.apps(listOf(element, motive) + cases + field)
    }

    fun generatedRecursor(
        inductive: UncheckedInductive,
        motivePolicy: CoreRecursorMotivePolicy,
        origin: LDeclarationOrigin,
    ): CoreRecursor =
        generatedRecursors(UncheckedInductiveBlock(listOf(inductive)), motivePolicy, origin).single()

    fun generatedRecursors(
        block: UncheckedInductiveBlock,
        motivePolicy: CoreRecursorMotivePolicy,
        origin: LDeclarationOrigin,
    ): List<CoreRecursor> {
        val recursors = ArrayList<CoreRecursor>(block.inductives.size)
        for (target in block.inductives) {
            recursors += CoreRecursorBuilder(block, target, motivePolicy, origin).build()
        }
        return recursors
    }

    fun generatedNestedRecursor(
        block: UncheckedInductiveBlock,
        motivePolicy: CoreRecursorMotivePolicy,
        origin: LDeclarationOrigin,
        knownFamily: (LName) -> LInductiveClass?,
    ): CoreRecursor? {
        val target = block.inductives.singleOrNull() ?: return null
        if (target.indexCount != 0) return null
        val spines = linkedMapOf<LymTerm.Const, CoreNestedSpine>()
        for (constructor in target.constructors) {
            for ((offset, field) in constructor.telescope.parameters.withIndex()) {
                if (offset < target.parameterCount) continue
                val container = nestedContainer(field.type, target, offset) ?: continue
                if (container in spines) continue
                val known = knownFamily(container.name) ?: continue
                val checked = CoreNestedSpine.checked(container, known) ?: continue
                spines[container] = checked
            }
        }
        if (spines.isEmpty()) return null
        return CoreRecursorBuilder(block, target, motivePolicy, origin, spines.values.toList()).build()
    }
}

private fun nestedContainer(type: LymTerm, family: UncheckedInductive, prefix: Int): LymTerm.Const? {
    val field = type as? LymTerm.App ?: return null
    val container = field.function as? LymTerm.Const ?: return null
    val recursive = field.argument.applicationSpine()
    val head = recursive.head as? LymTerm.Const ?: return null
    if (head.name != family.name || head.levels != family.levelArguments ||
        recursive.arguments.size != family.parameterCount) return null
    if (recursive.arguments.withIndex().any { (slot, parameter) -> (parameter as? LymTerm.BVar)?.index != prefix - slot - 1 }) {
        return null
    }
    return container
}

private class CoreRecursorBuilder(
    private val block: UncheckedInductiveBlock,
    private val target: UncheckedInductive,
    private val motivePolicy: CoreRecursorMotivePolicy,
    private val origin: LDeclarationOrigin,
    private val nestedSpines: List<CoreNestedSpine> = emptyList(),
) {
    private val infos: Map<LName, CoreInductiveInfo> =
        LinkedHashMap<LName, CoreInductiveInfo>(block.inductives.size).also { infos ->
            for (inductive in block.inductives) {
                infos[inductive.name] = inductive.info()
            }
        }
    private val targetInfo = infos.getValue(target.name)
    private val recursorName = target.name.child(if (nestedSpines.isEmpty()) "rec" else "nestedRec")
    private val parameterCount = target.parameterCount
    private val indexCount = targetInfo.indexCount
    private val blockNames: List<LName> =
        ArrayList<LName>(block.inductives.size).also { names ->
            for (inductive in block.inductives) {
                names += inductive.name
            }
        }
    private val constructorAnalyses: List<ConstructorAnalysis> = run {
        var constructorCount = 0
        for (inductive in block.inductives) {
            constructorCount += inductive.constructors.size
        }
        val analyses = ArrayList<ConstructorAnalysis>(constructorCount)
        for (inductive in block.inductives) {
            val info = infos.getValue(inductive.name)
            for (constructor in inductive.constructors) {
                analyses += analyzeConstructor(info, constructor)
            }
        }
        analyses
    }
    private val motiveLevelParameter =
        if (motivePolicy == CoreRecursorMotivePolicy.LARGE) freshMotiveLevelParameter() else null
    private val motiveSort =
        motiveLevelParameter?.let { LymTerm.Sort(CoreLevel.Param(it)) } ?: prop()
    private val recursorUniverseParameters =
        motiveLevelParameter?.let { levelParameter ->
            ArrayList<Int>(target.universeParameters.size + 1).also { parameters ->
                parameters += target.universeParameters
                parameters += levelParameter
            }
        } ?: target.universeParameters

    fun build(): CoreRecursor {
        val constructorCases = ArrayList<CoreRecursorCase>(constructorAnalyses.size)
        for (analysis in constructorAnalyses) {
            constructorCases += CoreRecursorCase(
                inductiveName = analysis.owner.inductive.name,
                constructorName = analysis.constructor.name,
                fieldCount = analysis.fieldCount,
                recursiveFields = java.util.List.copyOf(analysis.recursiveFields),
            )
        }
        return CoreRecursor(
            declaration = checkedDeclaration(
                name = recursorName,
                type = buildRecursorType(),
                value = null,
                transparency = CoreTransparency.OPAQUE,
                trusted = false,
                universeParameters = recursorUniverseParameters,
                origin = origin,
                kind = LDeclarationKind.KERNEL_DECLARATION,
            ),
            inductiveName = target.name,
            parameterCount = parameterCount,
            indexCount = indexCount,
            blockInductiveNames = blockNames,
            constructorCases = constructorCases,
            motiveLevelParameter = motiveLevelParameter,
            motivePolicy = motivePolicy,
            nestedSpines = nestedSpines,
        )
    }

    private fun buildRecursorType(): LymTerm {
        val scope = ScopedTermBuilder()
        fun bindParameters(index: Int, parameterRefs: List<ScopedBinder>): LymTerm {
            if (index == parameterCount) {
                return bindMotives(scope, parameterRefs, motiveRefs = emptyList(), motiveIndex = 0)
            }
            val domain = rebase(targetInfo.familyBinders[index].type, scope, parameterRefs)
            return scope.pi(targetInfo.familyBinders[index].safeName("p$index"), domain) { parameterRef ->
                bindParameters(index + 1, appendBinder(parameterRefs, parameterRef))
            }
        }
        return bindParameters(index = 0, parameterRefs = emptyList())
    }

    private fun bindMotives(
        scope: ScopedTermBuilder,
        parameterRefs: List<ScopedBinder>,
        motiveRefs: List<ScopedBinder>,
        motiveIndex: Int,
    ): LymTerm {
        if (motiveIndex == block.inductives.size) {
            return bindNestedMotives(scope, parameterRefs, motiveRefs, index = 0)
        }
        val info = infos.getValue(block.inductives[motiveIndex].name)
        val motiveType = buildMotiveType(scope, parameterRefs, info)
        val motiveName = "motive_${info.inductive.name.value.substringAfterLast('.')}"
        return scope.pi(motiveName, motiveType) { motiveRef ->
            bindMotives(scope, parameterRefs, appendBinder(motiveRefs, motiveRef), motiveIndex + 1)
        }
    }

    private fun bindNestedMotives(
        scope: ScopedTermBuilder, parameterRefs: List<ScopedBinder>, motiveRefs: List<ScopedBinder>, index: Int,
    ): LymTerm {
        val spine = nestedSpines.getOrNull(index) ?: return bindCases(scope, parameterRefs, motiveRefs, caseIndex = 0)
        val element = familyApp(scope, targetInfo, parameterRefs, emptyList())
        val type = LymTerm.Pi("children", spine.typeOf(element), motiveSort)
        return scope.pi("childrenMotive$index", type) {
            bindNestedMotives(scope, parameterRefs, appendBinder(motiveRefs, it), index + 1)
        }
    }

    private fun bindCases(
        scope: ScopedTermBuilder,
        parameterRefs: List<ScopedBinder>,
        motiveRefs: List<ScopedBinder>,
        caseIndex: Int,
    ): LymTerm {
        if (caseIndex == constructorAnalyses.size) {
            return bindNestedCases(scope, parameterRefs, motiveRefs, index = 0)
        }
        val analysis = constructorAnalyses[caseIndex]
        val caseType = buildCaseType(scope, parameterRefs, motiveRefs, analysis)
        val caseName = "case_${analysis.constructor.name.value.substringAfterLast('.')}"
        return scope.pi(caseName, caseType) {
            bindCases(scope, parameterRefs, motiveRefs, caseIndex + 1)
        }
    }

    private fun bindNestedCases(
        scope: ScopedTermBuilder, parameterRefs: List<ScopedBinder>, motiveRefs: List<ScopedBinder>, index: Int,
    ): LymTerm {
        val spine = nestedSpines.getOrNull(index) ?: return bindTarget(scope, parameterRefs, motiveRefs)
        fun element() = familyApp(scope, targetInfo, parameterRefs, emptyList())
        fun childrenAt(value: LymTerm) = scope.ref(motiveRefs[blockNames.size + index]).app(value)

        return scope.pi("emptyCase$index", childrenAt(spine.emptyAt(element()))) {
            val consType = scope.pi("child", element()) { child ->
                val childEvidence = motiveApp(scope, motiveRefs, target.name, emptyList(), scope.ref(child))
                scope.pi("childEvidence", childEvidence) {
                    scope.pi("rest", spine.typeOf(element())) { rest ->
                        scope.pi("restEvidence", childrenAt(scope.ref(rest))) {
                            childrenAt(spine.consAt(element(), scope.ref(child), scope.ref(rest)))
                        }
                    }
                }
            }
            scope.pi("consCase$index", consType) {
                bindNestedCases(scope, parameterRefs, motiveRefs, index + 1)
            }
        }
    }

    private fun buildMotiveType(
        scope: ScopedTermBuilder,
        parameterRefs: List<ScopedBinder>,
        info: CoreInductiveInfo,
    ): LymTerm {
        fun bindIndices(indexOffset: Int, indexRefs: List<ScopedBinder>): LymTerm {
            if (indexOffset == info.indexCount) {
                val targetType = familyApp(scope, info, parameterRefs, scopedTerms(scope, indexRefs))
                return scope.pi("target", targetType) {
                    motiveSort
                }
            }
            val oldBinderIndex = info.parameterCount + indexOffset
            val replacements = concatBinders(parameterRefs, indexRefs)
            val domain = rebase(info.familyBinders[oldBinderIndex].type, scope, replacements)
            return scope.pi(info.familyBinders[oldBinderIndex].safeName("i$indexOffset"), domain) { indexRef ->
                bindIndices(indexOffset + 1, appendBinder(indexRefs, indexRef))
            }
        }
        return bindIndices(indexOffset = 0, indexRefs = emptyList())
    }

    private fun bindTarget(
        scope: ScopedTermBuilder,
        parameterRefs: List<ScopedBinder>,
        motiveRefs: List<ScopedBinder>,
    ): LymTerm {
        fun bindIndices(indexOffset: Int, indexRefs: List<ScopedBinder>): LymTerm {
            if (indexOffset == indexCount) {
                val indexTerms = scopedTerms(scope, indexRefs)
                val targetType = familyApp(scope, targetInfo, parameterRefs, indexTerms)
                return scope.pi("target", targetType) { targetRef ->
                    motiveApp(scope, motiveRefs, target.name, scopedTerms(scope, indexRefs), scope.ref(targetRef))
                }
            }
            val oldBinderIndex = parameterCount + indexOffset
            val replacements = concatBinders(parameterRefs, indexRefs)
            val domain = rebase(targetInfo.familyBinders[oldBinderIndex].type, scope, replacements)
            return scope.pi(targetInfo.familyBinders[oldBinderIndex].safeName("i$indexOffset"), domain) { indexRef ->
                bindIndices(indexOffset + 1, appendBinder(indexRefs, indexRef))
            }
        }
        return bindIndices(indexOffset = 0, indexRefs = emptyList())
    }

    private fun buildCaseType(
        scope: ScopedTermBuilder,
        parameterRefs: List<ScopedBinder>,
        motiveRefs: List<ScopedBinder>,
        analysis: ConstructorAnalysis,
    ): LymTerm {
        fun bindField(fieldOffset: Int, fieldRefs: List<ScopedBinder>): LymTerm {
            if (fieldOffset == analysis.fieldCount) {
                val constructorRefs = concatBinders(parameterRefs, fieldRefs)
                val constructorArguments = scopedTerms(scope, constructorRefs)
                val indices = ArrayList<LymTerm>(analysis.resultIndices.size)
                for (indexTerm in analysis.resultIndices) {
                    indices += indexTerm.substituteTelescope(constructorArguments)
                }
                val target = LymTerm.Const(analysis.constructor.name, analysis.owner.levelArgs).apps(constructorArguments)
                return motiveApp(scope, motiveRefs, analysis.owner.inductive.name, indices, target)
            }
            val oldBinderIndex = parameterCount + fieldOffset
            val field = analysis.telescope.parameters[oldBinderIndex]
            val previousConstructorRefs = concatBinders(parameterRefs, fieldRefs)
            val domain = rebase(field.type, scope, previousConstructorRefs)
            val recursiveField = analysis.recursiveFields.firstOrNull { it.fieldOffset == fieldOffset }
            return scope.pi(field.safeName("field$fieldOffset"), domain) { fieldRef ->
                val nextFieldRefs = appendBinder(fieldRefs, fieldRef)
                if (recursiveField == null) {
                    bindField(fieldOffset + 1, nextFieldRefs)
                } else {
                    val ihType = recursiveEvidenceType(
                        scope,
                        motiveRefs,
                        recursiveField,
                        previousConstructorRefs,
                        fieldRef,
                        higherOrderRefs = emptyList(),
                    )
                    scope.pi("ih_${field.safeName("field$fieldOffset")}", ihType) {
                        bindField(fieldOffset + 1, nextFieldRefs)
                    }
                }
            }
        }
        return bindField(fieldOffset = 0, fieldRefs = emptyList())
    }

    private fun recursiveEvidenceType(
        scope: ScopedTermBuilder,
        motiveRefs: List<ScopedBinder>,
        recursiveField: CoreRecursiveField,
        previousConstructorRefs: List<ScopedBinder>,
        fieldRef: ScopedBinder,
        higherOrderRefs: List<ScopedBinder>,
    ): LymTerm {
        recursiveField.nestedSpineIndex?.let { index ->
            return scope.ref(motiveRefs[blockNames.size + index]).app(scope.ref(fieldRef))
        }
        if (higherOrderRefs.size == recursiveField.higherOrderBinders.size) {
            val replacements = concatBinders(previousConstructorRefs, higherOrderRefs)
            val replacementTerms = scopedTerms(scope, replacements)
            val recursiveIndices = ArrayList<LymTerm>(recursiveField.indexTerms.size)
            for (indexTerm in recursiveField.indexTerms) {
                recursiveIndices += indexTerm.substituteTelescope(replacementTerms)
            }
            val targetTerm = scope.ref(fieldRef).apps(scopedTerms(scope, higherOrderRefs))
            return motiveApp(scope, motiveRefs, recursiveField.inductiveName, recursiveIndices, targetTerm)
        }
        val binder = recursiveField.higherOrderBinders[higherOrderRefs.size]
        val replacements = concatBinders(previousConstructorRefs, higherOrderRefs)
        val domain = rebase(binder.type, scope, replacements)
        return scope.pi(binder.safeName("arg${higherOrderRefs.size}"), domain) { higherOrderRef ->
            recursiveEvidenceType(
                scope,
                motiveRefs,
                recursiveField,
                previousConstructorRefs,
                fieldRef,
                appendBinder(higherOrderRefs, higherOrderRef),
            )
        }
    }

    private fun analyzeConstructor(owner: CoreInductiveInfo, constructor: UncheckedConstructor): ConstructorAnalysis {
        val telescope = constructor.telescope
        if (telescope.parameters.size < parameterCount) {
            throw CoreKernelException(
                "constructor '${constructor.name}' does not bind $parameterCount inductive parameter(s)",
            )
        }
        val resultSpine = telescope.result.applicationSpine()
        if (resultSpine.head.headConst() != owner.inductive.name) {
            throw CoreKernelException("constructor '${constructor.name}' must return inductive type ${owner.inductive.name}")
        }
        if (resultSpine.arguments.size != owner.parameterCount + owner.indexCount) {
            throw CoreKernelException(
                "constructor '${constructor.name}' return type must apply ${owner.inductive.name} to " +
                    "${owner.parameterCount + owner.indexCount} argument(s)",
            )
        }
        val binderCount = telescope.parameters.size
        for (parameterIndex in 0 until parameterCount) {
            val argument = resultSpine.arguments[parameterIndex] as? LymTerm.BVar
            val expectedIndex = binderCount - 1 - parameterIndex
            if (argument?.index != expectedIndex) {
                throw CoreKernelException(
                    "constructor '${constructor.name}' return parameter ${parameterIndex + 1} " +
                        "must be the matching inductive parameter",
                )
            }
        }

        val recursiveFields = mutableListOf<CoreRecursiveField>()
        val fieldCount = telescope.parameters.size - parameterCount
        for (fieldOffset in 0 until fieldCount) {
            val oldBinderIndex = parameterCount + fieldOffset
            val field = telescope.parameters[oldBinderIndex]
            analyzeRecursiveField(constructor, field, fieldOffset, oldBinderIndex)?.let {
                recursiveFields += it
            }
        }

        return ConstructorAnalysis(
            owner = owner,
            constructor = constructor,
            telescope = telescope,
            fieldCount = fieldCount,
            resultIndices = resultSpine.arguments.drop(parameterCount),
            recursiveFields = recursiveFields,
        )
    }

    private fun analyzeRecursiveField(
        constructor: UncheckedConstructor,
        field: CoreBinding,
        fieldOffset: Int,
        constructorPrefixSize: Int,
    ): CoreRecursiveField? =
        analyzeRecursiveFieldType(
            constructor = constructor,
            field = field,
            fieldOffset = fieldOffset,
            type = field.type,
            constructorPrefixSize = constructorPrefixSize,
            higherOrderBinders = emptyList(),
        )

    private fun analyzeRecursiveFieldType(
        constructor: UncheckedConstructor,
        field: CoreBinding,
        fieldOffset: Int,
        type: LymTerm,
        constructorPrefixSize: Int,
        higherOrderBinders: List<CoreBinding>,
    ): CoreRecursiveField? {
        if (nestedSpines.isNotEmpty() && higherOrderBinders.isEmpty()) {
            val container = nestedContainer(type, target, constructorPrefixSize)
            val index = nestedSpines.indexOfFirst { it.head == container }
            if (index >= 0) {
                return CoreRecursiveField(fieldOffset, constructorPrefixSize, target.name, emptyList(), nestedSpineIndex = index)
            }
        }
        val spine = type.applicationSpine()
        val recursiveName = spine.head.headConst()?.takeIf { it in infos.keys }
        if (recursiveName != null) {
            val recursiveInfo = infos.getValue(recursiveName)
            if (spine.arguments.size != recursiveInfo.parameterCount + recursiveInfo.indexCount) {
                throw CoreKernelException(
                    "recursive field '${field.safeName("field$fieldOffset")}' of constructor '${constructor.name}' " +
                        "must fully apply $recursiveName",
                )
            }
            validateRecursiveFieldParameters(
                constructor,
                field,
                recursiveInfo,
                spine.arguments,
                constructorPrefixSize + higherOrderBinders.size,
            )
            return CoreRecursiveField(
                fieldOffset = fieldOffset,
                constructorPrefixSize = constructorPrefixSize,
                inductiveName = recursiveName,
                indexTerms = java.util.List.copyOf(spine.arguments.drop(recursiveInfo.parameterCount)),
                higherOrderBinders = java.util.List.copyOf(higherOrderBinders),
            )
        }

        if (type is LymTerm.Pi && !type.domain.containsAnyConst(infos.keys)) {
            return analyzeRecursiveFieldType(
                constructor = constructor,
                field = field,
                fieldOffset = fieldOffset,
                type = type.codomain,
                constructorPrefixSize = constructorPrefixSize,
                higherOrderBinders = appendCoreBinding(higherOrderBinders, CoreBinding(type.nameHint, type.domain)),
            )
        }

        return null
    }

    private fun validateRecursiveFieldParameters(
        constructor: UncheckedConstructor,
        field: CoreBinding,
        recursiveInfo: CoreInductiveInfo,
        arguments: List<LymTerm>,
        previousBinderCount: Int,
    ) {
        for (parameterIndex in 0 until recursiveInfo.parameterCount) {
            val argument = arguments[parameterIndex] as? LymTerm.BVar
            val expectedIndex = previousBinderCount - 1 - parameterIndex
            if (argument?.index != expectedIndex) {
                throw CoreKernelException(
                    "recursive field '${field.safeName("field")}' of constructor '${constructor.name}' " +
                        "must reuse inductive parameter ${parameterIndex + 1}",
                )
            }
        }
    }

    private fun familyApp(
        scope: ScopedTermBuilder,
        info: CoreInductiveInfo,
        parameterRefs: List<ScopedBinder>,
        indexTerms: List<LymTerm>,
    ): LymTerm {
        val arguments = ArrayList<LymTerm>(parameterRefs.size + indexTerms.size)
        for (parameterRef in parameterRefs) {
            arguments += scope.ref(parameterRef)
        }
        arguments += indexTerms
        return LymTerm.Const(info.inductive.name, info.levelArgs).apps(arguments)
    }

    private fun motiveApp(
        scope: ScopedTermBuilder,
        motiveRefs: List<ScopedBinder>,
        inductiveName: LName,
        indices: List<LymTerm>,
        target: LymTerm,
    ): LymTerm {
        val motiveIndex = blockNames.indexOf(inductiveName)
        if (motiveIndex < 0) {
            throw CoreKernelException("internal recursor builder missing motive for $inductiveName")
        }
        val arguments = ArrayList<LymTerm>(indices.size + 1)
        arguments += indices
        arguments += target
        return scope.ref(motiveRefs[motiveIndex]).apps(arguments)
    }

    private fun rebase(
        term: LymTerm,
        scope: ScopedTermBuilder,
        replacements: List<ScopedBinder>,
    ): LymTerm =
        term.substituteTelescope(scopedTerms(scope, replacements))

    private fun scopedTerms(scope: ScopedTermBuilder, binders: List<ScopedBinder>): List<LymTerm> {
        val terms = ArrayList<LymTerm>(binders.size)
        for (binder in binders) {
            terms += scope.ref(binder)
        }
        return terms
    }

    private fun concatBinders(
        left: List<ScopedBinder>,
        right: List<ScopedBinder>,
    ): List<ScopedBinder> {
        if (left.isEmpty()) return right
        if (right.isEmpty()) return left
        val result = ArrayList<ScopedBinder>(left.size + right.size)
        result += left
        result += right
        return result
    }

    private fun appendBinder(
        binders: List<ScopedBinder>,
        binder: ScopedBinder,
    ): List<ScopedBinder> {
        val result = ArrayList<ScopedBinder>(binders.size + 1)
        result += binders
        result += binder
        return result
    }

    private fun appendCoreBinding(
        binders: List<CoreBinding>,
        binder: CoreBinding,
    ): List<CoreBinding> {
        val result = ArrayList<CoreBinding>(binders.size + 1)
        result += binders
        result += binder
        return result
    }

    private fun freshMotiveLevelParameter(): Int =
        maxUniverseParameter(block) + 1

    private fun maxUniverseParameter(block: UncheckedInductiveBlock): Int {
        var max = -1
        for (inductive in block.inductives) {
            for (parameter in inductive.universeParameters) {
                if (parameter > max) max = parameter
            }
        }
        return max
    }

    private data class ConstructorAnalysis(
        val owner: CoreInductiveInfo,
        val constructor: UncheckedConstructor,
        val telescope: LymTermTelescope,
        val fieldCount: Int,
        val resultIndices: List<LymTerm>,
        val recursiveFields: List<CoreRecursiveField>,
    )
}

private data class ScopedBinder(
    val id: Int,
    val nameHint: String,
)

private class ScopedTermBuilder {
    private val binders = mutableListOf<ScopedBinder>()
    private val binderPositions = mutableMapOf<Int, Int>()
    private var nextId = 0

    fun ref(binder: ScopedBinder): LymTerm {
        val position = binderPositions[binder.id]
        if (position == null) {
            throw CoreKernelException("internal recursor builder lost binder '${binder.nameHint}'")
        }
        return LymTerm.BVar(binders.lastIndex - position, binder.nameHint)
    }

    fun pi(nameHint: String, domain: LymTerm, body: (ScopedBinder) -> LymTerm): LymTerm {
        val binder = ScopedBinder(nextId++, nameHint)
        binders += binder
        binderPositions[binder.id] = binders.lastIndex
        val codomain = try {
            body(binder)
        } finally {
            binderPositions.remove(binder.id)
            binders.removeAt(binders.lastIndex)
        }
        return LymTerm.Pi(nameHint, domain, codomain)
    }
}
