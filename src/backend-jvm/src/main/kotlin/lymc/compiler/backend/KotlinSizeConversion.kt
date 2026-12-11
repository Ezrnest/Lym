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
