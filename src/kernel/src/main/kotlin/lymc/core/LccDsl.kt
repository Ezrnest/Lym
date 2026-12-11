@file:OptIn(kotlin.contracts.ExperimentalContracts::class)

package lymc.core

import java.math.BigInteger
import kotlin.contracts.InvocationKind
import kotlin.contracts.contract

@DslMarker
annotation class LymLccDslMarker

inline fun lccTerm(block: LccTermScope.() -> LymTerm): LymTerm {
    contract { callsInPlace(block, InvocationKind.EXACTLY_ONCE) }
    return LccTermScope().block()
}

inline fun lccContext(block: LccContextBuilder.() -> Unit): CoreContext {
    contract { callsInPlace(block, InvocationKind.EXACTLY_ONCE) }
    val builder = LccContextBuilder()
    builder.block()
    return builder.build()
}

fun lccDeclaration(
    name: String,
    type: LymTerm,
    value: LymTerm? = null,
    transparency: CoreTransparency = CoreTransparency.TRANSPARENT,
    trusted: Boolean = false,
    universeParameters: List<Int> = emptyList(),
): UncheckedDeclaration =
    UncheckedDeclaration(
        name = LName(name),
        type = type,
        value = value,
        transparency = transparency,
        trusted = trusted,
        universeParameters = universeParameters,
    )

fun lccDefinition(
    name: String,
    type: LymTerm,
    value: LymTerm,
    transparency: CoreTransparency = CoreTransparency.TRANSPARENT,
    universeParameters: List<Int> = emptyList(),
): UncheckedDeclaration =
    lccDeclaration(
        name = name,
        type = type,
        value = value,
        transparency = transparency,
        universeParameters = universeParameters,
    )

fun lccTrustedAxiom(
    name: String,
    type: LymTerm,
    universeParameters: List<Int> = emptyList(),
): UncheckedDeclaration =
    lccDeclaration(
        name = name,
        type = type,
        transparency = CoreTransparency.OPAQUE,
        trusted = true,
        universeParameters = universeParameters,
    )

inline fun lccInductive(
    name: String,
    type: LymTerm,
    parameterCount: Int = 0,
    universeParameters: List<Int> = emptyList(),
    block: LccInductiveBuilder.() -> Unit,
): UncheckedInductive {
    contract { callsInPlace(block, InvocationKind.EXACTLY_ONCE) }
    val builder = LccInductiveBuilder()
    builder.block()
    val inductive = builder.build()
    val recordFieldNames = inductive.recordFieldNames
    return if (recordFieldNames != null) {
        UncheckedRecordClass(
            name = LName(name),
            type = type,
            constructors = inductive.constructors,
            universeParameters = universeParameters,
            parameterCount = parameterCount,
            fieldNames = recordFieldNames,
        )
    } else {
        UncheckedInductive(
            name = LName(name),
            type = type,
            constructors = inductive.constructors,
            universeParameters = universeParameters,
            parameterCount = parameterCount,
        )
    }
}

inline fun lccModule(block: LccModuleBuilder.() -> Unit): LymCoreModule {
    contract { callsInPlace(block, InvocationKind.EXACTLY_ONCE) }
    val builder = LccModuleBuilder()
    builder.block()
    return builder.build()
}

fun lccInductiveBlock(vararg inductives: UncheckedInductive): UncheckedInductiveBlock =
    UncheckedInductiveBlock(inductives.toList())

@LymLccDslMarker
open class LccTermScope @PublishedApi internal constructor(
    protected open val locals: List<LccDslLocal> = emptyList(),
) {
    val prop: LymTerm get() = lymc.core.prop()
    val bool: LymTerm get() = CorePrelude.boolType()
    val int: LymTerm get() = CorePrelude.intType()
    val unit: LymTerm get() = CorePrelude.unitType()
    val falseProp: LymTerm get() = CorePrelude.falseType()

    val trueValue: LymTerm get() = CorePrelude.trueValue()
    val falseValue: LymTerm get() = CorePrelude.falseValue()
    val unitValue: LymTerm get() = CorePrelude.unitValue()

    fun type(level: Int = 0): LymTerm = lymc.core.type(level)

    fun type(level: CoreLevel): LymTerm = lymc.core.type(level)

    fun sort(levelValue: Int): LymTerm = lymc.core.sort(level(levelValue))

    fun sort(level: CoreLevel): LymTerm = lymc.core.sort(level)

    fun level(value: Int): CoreLevel = lymc.core.level(value)

    fun universe(id: Int): CoreLevel = universeParam(id)

    fun const(name: String, vararg levels: CoreLevel): LymTerm.Const =
        LymTerm.Const(LName(name), levels.toList())

    fun const(name: LName, vararg levels: CoreLevel): LymTerm.Const =
        LymTerm.Const(name, levels.toList())

    val String.c: LymTerm.Const get() = const(this)

    val String.v: LymTerm get() = bound(this)

    fun bound(index: Int, nameHint: String? = null): LymTerm =
        lymc.core.bound(index, nameHint)

    fun bound(name: String): LymTerm {
        val position = locals.indexOfLast { it.name == name }
        if (position < 0) {
            throw IllegalArgumentException("unknown core binder '$name'")
        }
        return lymc.core.bound(locals.lastIndex - position, name)
    }

    fun app(function: LymTerm, vararg arguments: LymTerm): LymTerm =
        function.apps(arguments.asIterable())

    operator fun LymTerm.invoke(vararg arguments: LymTerm): LymTerm =
        app(this, *arguments)

    fun pi(name: String, domain: LymTerm, codomain: LymTerm): LymTerm =
        LymTerm.Pi(name, domain, codomain)

    inline fun pi(name: String, domain: LymTerm, codomain: LccTermScope.() -> LymTerm): LymTerm {
        contract { callsInPlace(codomain, InvocationKind.EXACTLY_ONCE) }
        return LymTerm.Pi(name, domain, extend(name, domain).codomain())
    }

    inline fun lam(name: String, domain: LymTerm, body: LccTermScope.() -> LymTerm): LymTerm {
        contract { callsInPlace(body, InvocationKind.EXACTLY_ONCE) }
        return LymTerm.Lam(name, domain, extend(name, domain).body())
    }

    inline fun let_(name: String, type: LymTerm, value: LymTerm, body: LccTermScope.() -> LymTerm): LymTerm {
        contract { callsInPlace(body, InvocationKind.EXACTLY_ONCE) }
        return LymTerm.Let(name, type, value, extend(name, type).body())
    }

    inline fun forall(name: String, domain: LymTerm, proposition: LccTermScope.() -> LymTerm): LymTerm {
        contract { callsInPlace(proposition, InvocationKind.EXACTLY_ONCE) }
        return pi(name, domain, proposition)
    }

    fun functionType(domain: LymTerm, codomain: LymTerm): LymTerm =
        pi("_", domain, codomain.shift(1))

    infix fun LymTerm.to(codomain: LymTerm): LymTerm =
        functionType(this, codomain)

    fun proj(structureName: String, fieldName: String, target: LymTerm): LymTerm =
        LymTerm.Proj(LName(structureName), fieldName, target)

    fun intLiteral(value: Int): LymTerm =
        intLiteral(BigInteger.valueOf(value.toLong()))

    fun intLiteral(value: Long): LymTerm =
        intLiteral(BigInteger.valueOf(value))

    fun intLiteral(value: BigInteger): LymTerm =
        LymTerm.Literal(CoreLiteral.IntValue(value))

    fun eq(
        type: LymTerm,
        left: LymTerm,
        right: LymTerm,
        sortLevel: CoreLevel = level(1),
        eqName: String = CorePrelude.EQ.value,
    ): LymTerm =
        const(eqName, sortLevel)(type, left, right)

    fun refl(
        type: LymTerm,
        value: LymTerm,
        sortLevel: CoreLevel = level(1),
        reflName: String = CorePrelude.EQ_REFL.value,
    ): LymTerm =
        const(reflName, sortLevel)(type, value)

    @PublishedApi
    internal fun extend(name: String, type: LymTerm): LccTermScope =
        LccTermScope(locals + LccDslLocal(name, type))
}

@LymLccDslMarker
class LccContextBuilder @PublishedApi internal constructor() : LccTermScope() {
    private var context = CoreContext.empty
    private val localBindings = mutableListOf<LccDslLocal>()
    override val locals: List<LccDslLocal>
        get() = localBindings

    fun bind(name: String, type: LymTerm) {
        context = context.extend(name, type)
        localBindings += LccDslLocal(name, type)
    }

    @PublishedApi
    internal fun build(): CoreContext = context
}

@LymLccDslMarker
class LccInductiveBuilder @PublishedApi internal constructor() : LccTermScope() {
    private val constructors = mutableListOf<UncheckedConstructor>()
    private var recordFieldNames: List<String>? = null

    fun constructor(name: String, type: LymTerm) {
        constructors += UncheckedConstructor(LName(name), type)
    }

    fun record(vararg fieldNames: String) {
        if (recordFieldNames != null) {
            throw IllegalArgumentException("record metadata already set")
        }
        recordFieldNames = fieldNames.toList()
    }

    @PublishedApi
    internal fun build(): LccInductiveBuild =
        LccInductiveBuild(constructors.toList(), recordFieldNames)
}

@PublishedApi
internal data class LccInductiveBuild(
    val constructors: List<UncheckedConstructor>,
    val recordFieldNames: List<String>?,
)

@LymLccDslMarker
class LccModuleBuilder @PublishedApi internal constructor() : LccTermScope() {
    @PublishedApi
    internal val items = mutableListOf<LymCoreItem>()

    fun declaration(declaration: UncheckedDeclaration) {
        items += LymCoreItem.Declaration(declaration)
    }

    fun definition(
        name: String,
        type: LymTerm,
        value: LymTerm,
        transparency: CoreTransparency = CoreTransparency.TRANSPARENT,
        universeParameters: List<Int> = emptyList(),
    ) {
        declaration(lccDefinition(name, type, value, transparency, universeParameters))
    }

    fun trustedAxiom(
        name: String,
        type: LymTerm,
        universeParameters: List<Int> = emptyList(),
    ) {
        declaration(lccTrustedAxiom(name, type, universeParameters))
    }

    inline fun inductive(
        name: String,
        type: LymTerm,
        parameterCount: Int = 0,
        universeParameters: List<Int> = emptyList(),
        block: LccInductiveBuilder.() -> Unit,
    ) {
        contract { callsInPlace(block, InvocationKind.EXACTLY_ONCE) }
        items += LymCoreItem.Inductive(lccInductive(name, type, parameterCount, universeParameters, block))
    }

    fun inductiveBlock(vararg inductives: UncheckedInductive) {
        items += LymCoreItem.InductiveBlock(UncheckedInductiveBlock(inductives.toList()))
    }

    @PublishedApi
    internal fun build(): LymCoreModule =
        LymCoreModule(items.toList())
}

data class LccDslLocal(
    val name: String,
    val type: LymTerm,
)
