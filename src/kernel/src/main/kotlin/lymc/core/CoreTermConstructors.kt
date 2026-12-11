package lymc.core

fun prop(): LymTerm =
    sort(PROP_SORT_LEVEL)

fun type(level: Int): LymTerm =
    type(CoreLevel.Fixed(level))

fun type(level: CoreLevel): LymTerm =
    sort(level.succ())

fun sort(level: CoreLevel): LymTerm =
    LymTerm.Sort(level)

fun bound(index: Int, nameHint: String? = null): LymTerm =
    LymTerm.BVar(index, nameHint)
