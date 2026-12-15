package lymc.compiler.backend

/** Emit the checked conversion from a natural to the native Size carrier. */
internal fun writeBigIntegerSizeConversion(capacityError: String, line: (String) -> Unit) {
    line("private fun size(value: java.math.BigInteger): Int {")
    line("    if (value.bitLength() >= Int.SIZE_BITS) {")
    line("        throw $capacityError(\"Size \$value exceeds native capacity of \${Int.MAX_VALUE}\")")
    line("    }")
    line("    return value.toInt()")
    line("}")
}

internal const val sizeAddition = "`\$addSize`"

/** Two nonnegative Ints sum to at most 2^32 - 2, so the sign bit detects every overflow. */
internal fun writeSizeAddition(capacityError: String, line: (String) -> Unit) {
    line("private fun $sizeAddition(left: Int, right: Int): Int {")
    line("    val sum = left + right")
    line("    if (sum < 0) {")
    line("        throw $capacityError(\"Size \${left.toLong() + right} exceeds native capacity of \${Int.MAX_VALUE}\")")
    line("    }")
    line("    return sum")
    line("}")
}
