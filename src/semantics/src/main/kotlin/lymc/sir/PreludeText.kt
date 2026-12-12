package lymc.sir

import java.math.BigInteger
import lymc.core.CoreLevel
import lymc.core.CorePrelude
import lymc.core.LName
import lymc.core.LymTerm
import lymc.core.level
import lymc.signature.preludeName

/** Use the checked String representation for compiler-generated declaration or field names. */
internal fun preludeText(text: String): LymTerm {
    fun constructor(name: LName, levels: List<CoreLevel>, vararg arguments: LymTerm): LymTerm {
        val head: LymTerm = LymTerm.Const(name, levels)
        return arguments.fold(head, LymTerm::App)
    }
    val char = LymTerm.Const(LName("lym.core.Char"))
    val rank = listOf(level(0))
    val empty = constructor(LName("lym.core.List.nil"), rank, char)
    val units = text.foldRight(empty) { character, tail ->
        val natural = CorePrelude.natLiteral(BigInteger.valueOf(character.code.toLong()))
        val integer = constructor(CorePrelude.INT.child("NonNeg"), emptyList(), natural)
        val unit = constructor(preludeName("lym.core.uint16FromIntWrapping"), emptyList(), integer)
        val head = constructor(LName("lym.core.Char.intro"), emptyList(), unit)
        constructor(LName("lym.core.List.cons"), rank, char, head, tail)
    }
    return constructor(LName("lym.core.String.intro"), emptyList(), units)
}
