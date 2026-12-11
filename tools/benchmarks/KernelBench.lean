import Lean.Environment

open Lean

def type0 : Expr := .sort (.succ .zero)
def idType : Expr := .lam `t type0 (.bvar 0) .default

def aliasName (i : Nat) : Name := .str .anonymous ("D" ++ toString i)
def aliasExpr (i : Nat) : Expr := .const (aliasName i) []
def checkedAliases (empty : Environment) : IO Environment := do
  let mut env := empty
  for i in [:129] do
    let value := if i == 0 then Expr.sort .zero else aliasExpr (i-1)
    let name := aliasName i
    let info := mkDefinitionValEx name [] type0 value (.regular (UInt32.ofNat (i+1))) .safe [name]
    let d := Declaration.defnDecl info
    match env.addDeclCore 0 d none with
    | .ok next => env := next
    | .error _ => throw (IO.userError s!"invalid definition at {i}")
  return env

def beta (depth : Nat) (seed : Expr) : Expr := Id.run do
  let mut e := seed
  for _ in [:depth] do
    e := .app idType e
  return e

def input (kind : String) (depth variant : Nat) (bad : Bool := false) : Expr := Id.run do
  if kind == "whnf" then return beta depth (.sort .zero)
  if kind == "aliases" then
    let arg := if bad then type0 else Expr.bvar 0
    return .lam `p (aliasExpr (depth-1)) (.app (.lam `q (.sort .zero) (.bvar 0) .default) arg) .default
  if kind == "binders" then
    let mut e : Expr := .bvar (variant % depth)
    for i in [:depth] do
      e := .lam `x (.bvar (depth - 1 - i)) e .default
    return .lam `a type0 e .default
  let arg := if bad then type0 else Expr.bvar 0
  let app := Expr.app (.lam `y (beta depth (.bvar 1)) (.bvar 0) .default) arg
  return .lam `a type0 (.lam `x (.bvar 0) app .default) .default

@[noinline] def query (env : Environment) (kind : String) (e : Expr) : Bool :=
  if kind == "whnf" then
    match Kernel.whnf env {} e with
    | .ok (.sort .zero) => true
    | _ => false
  else
    match Kernel.check env {} e with
    | .ok (.forallE ..) => true
    | _ => false

def main : IO Unit := do
  let empty ← mkEmptyEnvironment
  let aliases ← checkedAliases empty
  let count := 128
  for kind in ["binders", "conversion", "whnf", "aliases"] do
    let env := if kind == "aliases" then aliases else empty
    for depth in [16, 64, 128] do
      let terms := (Array.range count).map fun i => input kind depth i
      if kind == "conversion" || kind == "aliases" then
        match Kernel.check env {} (input kind depth 0 true) with
        | .error _ => pure ()
        | .ok _ => throw (IO.userError "invalid conversion accepted")
      for round in [:15] do
        let start ← IO.monoNanosNow
        for i in [:count] do
          unless query env kind terms[(i + round) % count]! do
            throw (IO.userError s!"failed {kind} {depth}")
        let elapsed := (← IO.monoNanosNow) - start
        if round >= 8 then IO.println s!"{kind},{depth},{round},{count},{elapsed}"
