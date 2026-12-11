import Lean.Environment
open Lean

def n : Expr := .const `Fixture.N []
def z : Expr := .const `Fixture.N.zero []
def succ (a : Expr) : Expr := .app (.const `Fixture.N.succ []) a
def le (a b : Expr) : Expr := mkApp2 (.const `Fixture.Le []) a b
def base (a : Expr) : Expr := .app (.const `Fixture.Le.base []) a
def step (a b h : Expr) : Expr := mkApp3 (.const `Fixture.Le.step []) a b h
def piE (s : Name) (t b : Expr) : Expr := .forallE s t b .default
def lamE (s : Name) (t b : Expr) : Expr := .lam s t b .default
def shapeN : Declaration := .inductDecl [] 0 [
  ⟨`Fixture.N, .sort (.succ .zero),
    [⟨`Fixture.N.zero, n⟩, ⟨`Fixture.N.succ, piE `k n n⟩]⟩] false
def shapeLe : Declaration := .inductDecl [] 0 [
  ⟨`Fixture.Le, piE `x n (piE `y n (.sort .zero)),
    [⟨`Fixture.Le.base, piE `y n (le z (.bvar 0))⟩,
     ⟨`Fixture.Le.step, piE `x n (piE `y n (piE `h (le (.bvar 1) (.bvar 0))
          (le (succ (.bvar 2)) (succ (.bvar 1)))))⟩]⟩] false
def shifted : Nat → Expr → Expr
  | 0, e => e
  | k+1, e => succ (shifted k e)
def goal (distance : Nat) : Expr := piE `x n (le (.bvar 0) (shifted distance (.bvar 0)))
inductive Case | valid | badBase | badStep deriving BEq
def proof (c : Case) (distance : Nat := 0) : Expr :=
  let motive := lamE `k n (le (.bvar 0) (shifted distance (.bvar 0)))
  let origin := base (if c == .badBase then succ z else shifted distance z)
  let induction := lamE `k n (lamE `ih (le (.bvar 0) (shifted distance (.bvar 0)))
    (if c == .badStep then base (succ (.bvar 1)) else step (.bvar 1) (shifted distance (.bvar 1)) (.bvar 0)))
  lamE `x n (mkApp4 (.const `Fixture.N.rec [.zero]) motive origin induction (.bvar 0))
def theoremDecl (name : Name) (body : Expr) (distance : Nat := 0) : Declaration :=
  .thmDecl (mkTheoremValEx name [] (goal distance) body [name])
def describe : Kernel.Exception → String
  | .unknownConstant _ name => "unknown constant " ++ toString name
  | .other msg => msg
  | .appTypeMismatch .. => "application type mismatch"
  | .exprTypeMismatch .. => "expression type mismatch"
  | .declTypeMismatch .. => "declaration type mismatch"
  | _ => "other kernel error"
def context : IO Kernel.Environment := do
  let mut env := (← mkEmptyEnvironment).toKernelEnv
  for decl in [shapeN, shapeLe] do
    match env.addDeclCore 0 decl none with
    | .ok next => env := next
    | .error e => throw (IO.userError ("invalid inductive declaration: " ++ describe e))
  return env
@[noinline] def register (env : Kernel.Environment) (name : Name) (decl : Declaration) : Except Kernel.Exception Kernel.Environment := do
  let next ← env.addDeclCore 0 decl none
  match next.find? name with
  | some (.thmInfo _) => return next
  | _ => throw (.other "kernel returned an environment without the theorem")
def main (args : List String) : IO Unit := do
  let env ← context
  let valid := proof .valid
  match register env `Fixture.reflexive (theoremDecl `Fixture.reflexive valid) with
  | .ok _ => pure ()
  | .error e => throw (IO.userError ("valid theorem rejected: " ++ describe e))
  IO.println "VALID registered"
  for (c, label) in [(Case.badBase,"BAD_BASE"), (Case.badStep,"BAD_STEP")] do
    match env.addDeclCore 0 (theoremDecl `Fixture.rejected (proof c)) none with
    | .error e@(.appTypeMismatch ..) | .error e@(.exprTypeMismatch ..) | .error e@(.declTypeMismatch ..) =>
        IO.println (label ++ " rejected: " ++ describe e)
    | .error e => throw (IO.userError ("unexpected rejection: " ++ describe e))
    | .ok _ => throw (IO.userError (label ++ " unexpectedly accepted"))
  if args == ["validate"] then return
  unless args == ["measure"] do throw (IO.userError "expected validate or measure")
  let names := (Array.range 128).map fun i => Name.str `Fixture ("batch" ++ toString i)
  for kind in ["shared", "varied"] do
    let declarations := (Array.range names.size).map fun i =>
      let distance := i % 8
      if kind == "shared" then theoremDecl names[i]! valid
      else theoremDecl names[i]! (proof .valid distance) distance
    for round in [:15] do
      let mut batchEnv := env
      let start ← IO.monoNanosNow
      for i in [:names.size] do
        let j := (i + round) % names.size
        match register batchEnv names[j]! declarations[j]! with
        | .ok next => batchEnv := next
        | .error e => throw (IO.userError ("valid theorem rejected in batch: " ++ describe e))
      let elapsed := (← IO.monoNanosNow) - start
      if round >= 8 then IO.println s!"sample,{kind},{round},{names.size},{elapsed}"
