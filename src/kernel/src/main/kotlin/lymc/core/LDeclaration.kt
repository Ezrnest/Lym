package lymc.core

enum class CoreTransparency {
    TRANSPARENT,
    OPAQUE,
}

enum class LDeclarationKind {
    CHECKED_DEFINITION,
    KERNEL_DECLARATION,
    TRUSTED_AXIOM,
    CHECKED_THEOREM,
    IMPORTED_DEFINITION,
    IMPORTED_THEOREM;

    internal val fromInterface get() = this == IMPORTED_DEFINITION || this == IMPORTED_THEOREM
    val definition get() = this == CHECKED_DEFINITION || this == IMPORTED_DEFINITION
    val theorem get() = this == CHECKED_THEOREM || this == IMPORTED_THEOREM
    internal val recordsDependencies get() = theorem || this == IMPORTED_DEFINITION
}

enum class LDeclarationOrigin {
    USER_CHECKED,
    KERNEL_GENERATED,
}

interface DeclarationShape {
    val name: LName
    val type: LymTerm
    val value: LymTerm?
    val transparency: CoreTransparency
    val trusted: Boolean
    val universeParameters: List<Int>
}

data class UncheckedDeclaration(
    override val name: LName,
    override val type: LymTerm,
    override val value: LymTerm? = null,
    override val transparency: CoreTransparency = CoreTransparency.TRANSPARENT,
    override val trusted: Boolean = false,
    override val universeParameters: List<Int> = emptyList(),
) : DeclarationShape

@ConsistentCopyVisibility
data class LDeclaration internal constructor(
    override val name: LName,
    override val type: LymTerm,
    override val value: LymTerm? = null,
    override val transparency: CoreTransparency = CoreTransparency.TRANSPARENT,
    override val trusted: Boolean = false,
    override val universeParameters: List<Int> = emptyList(),
    val origin: LDeclarationOrigin,
    val kind: LDeclarationKind,
    val proofDependencies: Set<LName> = emptySet(),
) : DeclarationShape

internal val LDeclaration.isOpaqueCheckedTheorem: Boolean
    get() = kind == LDeclarationKind.CHECKED_THEOREM && transparency == CoreTransparency.OPAQUE

internal val UncheckedDeclaration.effectiveKind: LDeclarationKind
    get() = when {
        trusted -> LDeclarationKind.TRUSTED_AXIOM
        value == null -> LDeclarationKind.KERNEL_DECLARATION
        else -> LDeclarationKind.CHECKED_DEFINITION
    }

internal fun UncheckedDeclaration.toCheckedDeclaration(
    origin: LDeclarationOrigin,
    kind: LDeclarationKind = effectiveKind,
): LDeclaration =
    checkedDeclaration(
        name = name,
        type = type,
        value = value,
        transparency = transparency,
        trusted = trusted,
        universeParameters = universeParameters,
        origin = origin,
        kind = kind,
    )

internal fun checkedDeclaration(
    name: LName,
    type: LymTerm,
    value: LymTerm? = null,
    transparency: CoreTransparency = CoreTransparency.TRANSPARENT,
    trusted: Boolean = false,
    universeParameters: List<Int> = emptyList(),
    origin: LDeclarationOrigin,
    kind: LDeclarationKind = when {
        trusted -> LDeclarationKind.TRUSTED_AXIOM
        value == null -> LDeclarationKind.KERNEL_DECLARATION
        else -> LDeclarationKind.CHECKED_DEFINITION
    },
    proofDependencies: Set<LName> = emptySet(),
): LDeclaration =
    LDeclaration(
        name = name,
        type = type,
        value = value,
        transparency = transparency,
        trusted = trusted,
        universeParameters = java.util.List.copyOf(universeParameters),
        origin = origin,
        kind = kind,
        proofDependencies = java.util.Set.copyOf(proofDependencies),
    )
