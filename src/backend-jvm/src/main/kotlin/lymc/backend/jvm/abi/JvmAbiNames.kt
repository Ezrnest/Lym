package lymc.backend.jvm.abi

import java.util.HexFormat

private const val identifier = """[\p{L}_$][\p{L}\p{Nd}_$]*"""

/** JVM binary names now live in the source package. Archive metadata may only name class files,
 * never resources, relative paths, the launcher's implementation or a package's function object. */
internal val sharedLibraryClass = Regex(
    """(?!(?:java|lym/generated)/)(?:$identifier/)*(?![$]Fns(?:\$|\.))$identifier\.class"""
)

// The lexer excludes '$'. Escapes cannot capture a valid source name or a generated role suffix.
private fun identifierPart(source: String): String = buildString {
    require(source.isNotEmpty()) { "empty JVM identifier" }
    for (char in source) {
        if (char == '_' || char.isLetter() || isNotEmpty() && char.isDigit()) append(char)
        else append("\$u").append(char.code.toString(16).padStart(4, '0'))
    }
}

/** The filename already includes a discriminator for duplicate package files.
 * The ordinary .lym suffix can be implicit, but Foo.lymx must stay distinct. */
internal fun jvmClassName(qualifiedName: String): String {
    val parts = qualifiedName.split('.')
    val owner = parts.dropLast(1)
    val file = owner.lastOrNull()?.takeIf { it.startsWith("\$private") }?.let {
        HexFormat.of().parseHex(it.removePrefix("\$private")).decodeToString()
            .substringAfterLast('/').substringAfterLast('\\')
    }
    val suffix = when {
        file == null -> ""
        file.endsWith(".lym") && file.length > 4 -> "\$p" + identifierPart(file.removeSuffix(".lym"))
        else -> "\$p\$f" + identifierPart(file)
    }
    val packages = if (file == null) owner else owner.dropLast(1)
    return (packages + parts.last()).joinToString(".", transform = ::identifierPart) + suffix
}

internal fun providerNominalClassEntry(owner: String): String = jvmClassName(owner).replace('.', '/') + ".class"

private const val abiRoot = "lym/abi"

/** Encode a JVM type, including type arguments on generic callable endpoints. Primitive codes are
 * their JVM descriptors. References are self-delimiting, so a sequence of codes needs no separators.
 * Retain an already encoded structural layout as-is to avoid repeated escaping in nested types. */
private fun typeCode(descriptor: String): String {
    val element = descriptor.trimStart('[')
    val dimensions = "A".repeat(descriptor.length - element.length)
    val code = when (element) {
        "Ljava/lang/Object;" -> "O"
        "Ljava/math/BigInteger;" -> "N"
        "Ljava/lang/String;" -> "T"
        "Lkotlin/Unit;" -> "U"
        else -> if (element.length == 1) element else {
            require(element.startsWith('L') && element.endsWith(';')) { "invalid JVM carrier descriptor" }
            val name = element.substring(1, element.lastIndex)
            val token = when {
                name.startsWith("$abiRoot/Fn\$") -> "F" + name.substringAfter('$')
                name.startsWith("$abiRoot/Pair\$") -> "P" + name.substringAfter('$')
                name.startsWith("$abiRoot/Tuple\$") -> "Q" + name.substringAfter('$')
                else -> buildString {
                    append('L')
                    for (character in name) when (character) {
                        '/' -> append('_')
                        '_', '$' -> append('$').append(character)
                        '<' -> append("\$b")
                        '>' -> append("\$e")
                        ';' -> append("\$s")
                        '[' -> append("\$a")
                        else -> append(character)
                    }
                }
            }
            "${token.first()}${token.length - 1}_${token.drop(1)}"
        }
    }
    return dimensions + code
}

internal fun callableClassName(parameter: String?, result: String): String =
    "$abiRoot/Fn\$" + parameter?.let(::typeCode).orEmpty() + typeCode(result)

internal fun productClassName(fields: List<String>): String =
    "$abiRoot/" + (if (fields.size == 2) "Pair" else "Tuple") + "\$" + fields.joinToString("", transform = ::typeCode)

internal fun variantClassName(classifier: String, specialization: List<List<String?>>?): String {
    val name = jvmClassName(classifier).replace('.', '/')
    if (specialization == null) return name
    // A nonuniform family may have different constructor arities after erasure, even for the
    // same total number of fields. Keep the boundaries and the recursive slots explicit.
    return name + "\$s" + specialization.joinToString("X") { fields ->
        fields.joinToString("") { it?.let(::typeCode) ?: "R" }
    }
}

internal fun variantConstructorName(owner: String, constructor: String): String =
    owner + "$" + identifierPart(constructor.substringAfterLast('.'))

private val reservedMethods = Regex(
    """equals|hashCode|toString|getClass|wait|notify|notifyAll|finalize|clone|size|(?:packText|unpackText)[0-9]+|(?:get|set)[FS][0-9]+|truncateFiniteFloat64|_+"""
)

private fun methodName(spelling: String): String =
    if (reservedMethods.matches(spelling)) "$spelling\$" else identifierPart(spelling)

/** Overrides keep their slot's spelling across independently compiled libraries. */
internal fun virtualSlotMethodName(slot: String): String = methodName(slot.substringAfterLast('.'))

/** Logical suffixes, including overload digests, belong solely to the checked identity. */
internal fun jvmMethodStem(symbol: String): String =
    if (symbol.endsWith(".\$construct")) methodName(symbol.substringBeforeLast('.').substringAfterLast('.'))
    else methodName(symbol.substringAfterLast('.').substringBefore('$').ifEmpty { "fn" })
