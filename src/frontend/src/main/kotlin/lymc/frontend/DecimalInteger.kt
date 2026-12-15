package lymc.frontend

import java.math.BigInteger
import kotlin.math.log10

// BigInteger indexes bits with Int. Only reject lengths that cannot fit even
// with a leading 1. BigInteger itself checks the final, partly representable length.
private val maxDecimalDigits = (Int.MAX_VALUE * log10(2.0)).toInt() + 1
private const val leafDigits = 1024

/** The lexer has already checked that every character is a BMP decimal digit. */
internal fun decimalMagnitude(text: CharSequence): BigInteger {
    if (text.length <= leafDigits) return BigInteger(text.toString())
    val first = text.indexOfFirst { it.digitToInt() != 0 }
    if (first < 0) return BigInteger.ZERO
    if (text.length - first > maxDecimalDigits) throw ArithmeticException("BigInteger capacity exceeded")

    // Avoid accumulating the entire prefix one short word at a time. Balanced
    // products share at most two distinct powers of ten at each depth.
    val powers = mutableMapOf<Int, BigInteger>()
    fun read(start: Int, end: Int): BigInteger {
        val length = end - start
        if (length <= leafDigits) return BigInteger(text.subSequence(start, end).toString())
        val trailing = length / 2
        val high = read(start, end - trailing)
        val low = read(end - trailing, end)
        if (high.signum() == 0) return low
        return high * powers.getOrPut(trailing) { BigInteger.TEN.pow(trailing) } + low
    }
    return read(first, text.length)
}

internal inline fun <T> Token.readInteger(diagnostics: DiagnosticBag, parse: () -> T): T? = try {
    parse()
} catch (_: ArithmeticException) {
    diagnostics.add(Diagnostic(Severity.ERROR, "integer literal exceeds the compiler's arbitrary-precision capacity",
        span, "source.integer.capacity"))
    null
}
