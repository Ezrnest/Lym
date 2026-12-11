package lymc.frontend

/** Public lym.core spellings available before explicit imports and local declarations. */
val defaultCoreSpellings: Set<String> = java.util.Set.of(
    "Bool", "Bool.true", "Bool.false", "Bool.rec", "Unit", "Unit.unit", "Unit.rec",
    "False", "False.rec", "Eq", "Eq.refl", "Eq.rec", "Nat", "Nat.Zero", "Nat.Succ", "Nat.rec",
    "Nothing", "Nothing.rec", "Sigma", "Sigma.intro", "Sigma.rec", "Sigma.first", "Sigma.second",
    "Int", "Int.NonNeg", "Int.NegSucc", "Int.rec", "String", "Char", "UInt16", "Int32", "Int64", "Float64",
    "List", "List.nil", "List.cons",
    "Size", "Size.intro", "Size.toNat", "sizeAdd", "sizeSubtract", "sizeLess", "sizeLessEqual", "sizeGreater", "sizeGreaterEqual", "sizeEqual",
    "Option", "Option.none", "Option.some", "Result", "Result.ok", "Result.err", "Pair", "Pair.intro", "Pair.first", "Pair.second",
    "Exception", "RuntimeException",
)

/** Prelude declarations used by proposition notation. */
val defaultLogicConnectiveSpellings: Set<String> = java.util.Set.of("And", "Or", "Not", "Iff")
