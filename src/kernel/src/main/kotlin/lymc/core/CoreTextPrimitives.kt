package lymc.core

/** The checked List<Char> view of an immutable UTF-16 sequence. */
internal class CoreTextPrimitives private constructor(
    val roles: CoreTextLayoutRoles,
    private val text: LInductiveClass,
    textConstructor: LConstructor,
    private val character: LInductiveClass,
    charConstructor: LConstructor,
    private val unitsLayout: CoreScalarPrimitives,
    private val list: LInductiveClass,
    nil: LConstructor,
    cons: LConstructor,
    private val projections: Map<LName, LDeclaration>,
) {
    val type = LymTerm.Const(text.name)
    private val constructor = LymTerm.Const(textConstructor.name)
    private val unitConstructor = LymTerm.Const(charConstructor.name)
    private val listNil = LymTerm.Const(nil.name, unitLevel)
    private val listCons = LymTerm.Const(cons.name, unitLevel)
    val unitType = LymTerm.Const(character.name)
    private val emptyUnits = listNil.app(unitType)
    private val prependUnit = listCons.app(unitType)
    private val families = listOf(text, character, list)
    val requiredNames = families.flatMapTo(mutableSetOf()) { family ->
        listOf(family.name, family.recursor.recursorName) + family.constructors.map { it.name }
    } + unitsLayout.requiredNames + projections.keys

    fun owns(recursor: CoreRecursor): Boolean = text.recursor === recursor

    fun belongsTo(declarations: Map<LName, LDeclaration>, inductives: Map<LName, LInductiveClass>): Boolean =
        families.all { inductives[it.name] === it && installed(it, declarations::get) } &&
            projections.all { (name, projection) -> declarations[name] === projection } &&
            unitsLayout.installedIn(declarations, inductives)

    fun sameRegistration(other: CoreTextPrimitives): Boolean =
        text === other.text && character === other.character && list === other.list && unitsLayout.sameRegistration(other.unitsLayout)

    fun constructorView(value: String): LymTermSpine = LymTermSpine(constructor, listOf(units(value)))

    fun isConstructor(head: LymTerm.Const): Boolean = head == constructor

    fun packUnits(units: LymTerm): LymTerm.Literal? = decodeUnits(units)?.let(CorePrelude::textLiteral)

    fun encodeUnit(value: Char): LymTerm = unitConstructor.app(LymTerm.Literal(CoreLiteral.UInt16Value(value)))

    fun units(value: String): LymTerm {
        if (value.isEmpty()) return emptyUnits
        val distinctUnits = HashMap<Char, LymTerm>()
        var result = emptyUnits
        for (offset in value.indices.reversed()) {
            val unit = value[offset]
            result = prependUnit.app(distinctUnits.getOrPut(unit) { encodeUnit(unit) }).app(result)
        }
        return result
    }

    fun matches(value: String, term: LymTerm, expose: (LymTerm) -> LymTerm): Boolean {
        val units = constructorUnits(term, expose) ?: return false
        var offset = 0
        return visitUnits(units, expose) { unit -> offset < value.length && value[offset++] == unit } && offset == value.length
    }

    fun decode(term: LymTerm, expose: (LymTerm) -> LymTerm = { it }): String? =
        constructorUnits(term, expose)?.let { decodeUnits(it, expose) }

    private fun decodeUnits(units: LymTerm, expose: (LymTerm) -> LymTerm = { it }): String? {
        val value = StringBuilder()
        val complete = visitUnits(units, expose) {
            value.append(it)
            true
        }
        return if (complete) value.toString() else null
    }

    private fun constructorUnits(term: LymTerm, expose: (LymTerm) -> LymTerm): LymTerm? {
        val spine = expose(term).applicationSpine()
        return spine.arguments.singleOrNull()?.takeIf { spine.head == constructor }
    }

    private fun decodeUnit(term: LymTerm, expose: (LymTerm) -> LymTerm): Char? {
        val spine = expose(term).applicationSpine()
        if (spine.head != unitConstructor) return null
        val code = spine.arguments.singleOrNull() ?: return null
        return (unitsLayout.read(code, expose) as? CoreLiteral.UInt16Value)?.value
    }

    private inline fun visitUnits(units: LymTerm, noinline expose: (LymTerm) -> LymTerm, visit: (Char) -> Boolean): Boolean {
        var current = units
        while (true) {
            val spine = expose(current).applicationSpine()
            if (spine.arguments.firstOrNull()?.let(expose) != unitType) return false
            when (spine.head) {
                listNil -> return spine.arguments.size == 1
                listCons -> {
                    if (spine.arguments.size != 3) return false
                    val unit = decodeUnit(spine.arguments[1], expose) ?: return false
                    if (!visit(unit)) return false
                    current = spine.arguments[2]
                }
                else -> return false
            }
        }
    }

    companion object {
        const val RULE_ID = "text.utf16.v3"
        private val unitLevel = listOf(level(0))

        fun checkedLayout(environment: LymEnvironment, roles: CoreTextLayoutRoles): CoreTextPrimitives? {
            val text = environment.lookupInductive(roles.text) ?: return null
            val character = environment.lookupInductive(roles.character) ?: return null
            val units = environment.scalars.byType[CoreScalarType.UINT16] ?: return null
            val list = environment.lookupInductive(roles.list) ?: return null
            val charConstructor = primary(environment, character, listOf(units.type)) ?: return null
            val charList = LymTerm.Const(list.name, unitLevel).app(LymTerm.Const(character.name))
            val textConstructor = primary(environment, text, listOf(charList)) ?: return null
            val (nil, cons) = listConstructors(environment, list) ?: return null
            val projections = listOf(text, character).filterIsInstance<LRecordClass>()
                .flatMap { it.projectionNames }.associateWith { environment.lookup(it) ?: return null }
            return CoreTextPrimitives(roles, text, textConstructor, character, charConstructor, units, list, nil, cons, projections)
        }

        private fun primary(environment: LymEnvironment, family: LInductiveClass, domains: List<LymTerm>): LConstructor? {
            if (!validFamily(environment, family, 0) || family.type != type(0) || family.universeParameters.isNotEmpty()) return null
            val constructor = family.constructors.singleOrNull() ?: return null
            if (family is LRecordClass && (family.constructorName != constructor.name || family.fieldCount != domains.size)) return null
            val result: LymTerm = LymTerm.Const(family.name)
            val expected = domains.foldRight(result) { domain, rest -> LymTerm.Pi(null, domain, rest) }
            return constructor.takeIf {
                constructor.name == family.name.child("intro") && constructor.type == expected &&
                    family.recursor.constructorCases == listOf(CoreRecursorCase(family.name, constructor.name, domains.size, emptyList()))
            }
        }

        private fun listConstructors(environment: LymEnvironment, family: LInductiveClass): Pair<LConstructor, LConstructor>? {
            if (family is LRecordClass || !validFamily(environment, family, 1) || family.constructors.size != 2) return null
            val universe = family.universeParameters.singleOrNull()?.let(CoreLevel::Param) ?: return null
            val elementSort = type(universe)
            if (family.type != LymTerm.Pi(null, elementSort, elementSort)) return null
            val nil = family.constructors.singleOrNull { it.name == family.name.child("nil") } ?: return null
            val cons = family.constructors.singleOrNull { it.name == family.name.child("cons") } ?: return null
            val list = LymTerm.Const(family.name, listOf(universe))
            if (nil.type != LymTerm.Pi(null, elementSort, list.app(bound(0)))) return null
            val tail = LymTerm.Pi(null, list.app(bound(1)), list.app(bound(2)))
            if (cons.type != LymTerm.Pi(null, elementSort, LymTerm.Pi(null, bound(0), tail))) return null
            val nilCase = CoreRecursorCase(family.name, nil.name, 0, emptyList())
            val consCase = CoreRecursorCase(family.name, cons.name, 2, listOf(CoreRecursiveField(1, 2, family.name, emptyList())))
            val cases = family.recursor.constructorCases
            if (cases.size != 2 || nilCase !in cases || consCase !in cases) return null
            return nil to cons
        }

        private fun validFamily(environment: LymEnvironment, family: LInductiveClass, parameters: Int): Boolean {
            val recursor = family.recursor
            val motiveLevel = recursor.motiveLevelParameter ?: return false
            return family.origin == LDeclarationOrigin.KERNEL_GENERATED &&
                family.parameterCount == parameters && family.indexCount == 0 && installed(family, environment::lookup) &&
                recursor.inductiveName == family.name && recursor.parameterCount == parameters && recursor.indexCount == 0 &&
                recursor.blockInductiveNames == listOf(family.name) && recursor.motivePolicy == CoreRecursorMotivePolicy.LARGE &&
                recursor.universeParameters == family.universeParameters + motiveLevel
        }

        private inline fun installed(family: LInductiveClass, declaration: (LName) -> LDeclaration?): Boolean =
            declaration(family.name) === family.declaration && declaration(family.recursor.recursorName) === family.recursor.declaration &&
                family.constructors.all { declaration(it.name) === it.declaration }
    }
}

internal data class CoreTextLayoutRoles(val text: LName, val character: LName, val list: LName)
