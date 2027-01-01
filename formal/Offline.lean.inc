-- Embedded after Solver and ProductRange for deferred elaboration by Lean.
namespace TsSolver
open Lean Elab Tactic

private def integerSyntax (n : Int) : TacticM (TSyntax `term) := do
  let digits := Syntax.mkNumLit (toString n.natAbs)
  if n < 0 then `(-$digits:num) else `($digits:num)

-- In offline mode the same inferLoop runs during elaboration. Substitute
-- the actual arguments only after solving the generic recurrence.
private partial def expandCalls (j : Json) (env : Option (Array Json) := none) : Except String Json := do
  let .arr a := j | return j
  if a[0]? == some (toJson "loop") then
    let solution ← inferLoop a[1]!
    let args ← (← a[2]!.getArr?).mapM fun arg => expandCalls arg env
    return ← expandCalls (← solution.getObjVal? "summary") (some args)
  if let some args := env then
    if a[0]? == some (toJson "var") then
      let some arg := args[← a[1]!.getNat?]? | throw "bad loop argument"
      return arg
  return Json.arr (← a.mapM fun arg => expandCalls arg env)

private def syntaxOf (vars : Array Ident) : Term → MacroM (TSyntax `term)
  | .lit n => do
    let k := Syntax.mkNumLit (toString n.natAbs)
    if n < 0 then `((-$k:num : Int)) else `(($k:num : Int))
  | .flag true => `(True)
  | .flag false => `(False)
  | .leak _ => Macro.throwError "unexpected trace in recurrence"
  | .col i => do
    let v := vars[i]!
    `($v)
  | .neg x => do `((¬ $(← syntaxOf vars x)))
  | .ite c x y => do
    let test ← syntaxOf vars c
    let a ← syntaxOf vars x
    let b ← syntaxOf vars y
    `((if $test then $a else $b))
  | .bin op x y => do
    let a ← syntaxOf vars x
    let b ← syntaxOf vars y
    match op with
    | .add => `(($a + $b))
    | .sub => `(($a - $b))
    | .mul => `(($a * $b))
    | .div => `((Int.tdiv $a $b))
    | .rem => `((Int.tmod $a $b))
    | .eq => `(($a = $b))
    | .lt => `(($a < $b))
    | .le => `(($a ≤ $b))
    | .gt => `(($a > $b))
    | .ge => `(($a ≥ $b))
    | .both => `(($a ∧ $b))
    | .either => `(($a ∨ $b))
    | .imp => `(($a → $b))

scoped macro "ts_term " s:str "[" vs:ident,* "]" : term => do
  let vars := vs.getElems
  let .ok (t,_) := Json.parse s.getString >>= (fun j => expandCalls j) >>= parse vars.size
    | Macro.throwError "invalid recurrence expression"
  syntaxOf vars t

private def ranking (s : String) (vs : Array Ident) : MacroM Ident := do
  let .ok sol := Json.parse s >>= inferLoop | Macro.throwError "no recurrence"
  let .ok i := sol.getObjVal? "rank" >>= Json.getNat? | Macro.throwError "no rank"
  return vs[i]!

scoped macro "ts_rank " s:str "[" vs:ident,* "]" : term => do
  let n ← ranking s.getString vs.getElems
  `($n)

scoped macro "ts_induct " s:str "[" vs:ident,* "]" : tactic => do
  let n ← ranking s.getString vs.getElems
  `(tactic| ts_step $n)

private def readDeferred (j : Json) : Except String Problem := do
  let pre ← expandCalls (← j.getObjVal? "pre")
  readProblem (j.setObjVal! "pre" pre)

elab "ts_find " s:str : tactic => do
  let .ok problem := Json.parse s.getString >>= readDeferred
    | throwError "invalid feasibility problem"
  let some row := (search problem).feasible | throwError "no feasible witness found"
  for n in row do
    let value ← integerSyntax n
    evalTactic (← `(tactic| refine Exists.intro ($value : Int) ?_))
  evalTactic (← `(tactic| first | decide | (simp <;> decide)))

elab "ts_box " s:str "[" vs:ident,* "]" : tactic => do
  let args := vs.getElems
  let .ok t := Json.parse s.getString >>= (fun j => expandCalls j) >>= prop args.size
    | throwError "invalid interval goal"
  let hints := products args.size (.flag true) none 0 t
  if hints.isEmpty then throwError "no products"
  evalTactic (← `(tactic| intros))
  for hint in hints do
    let .ok h := hint.getArr? | throwError "invalid hint"
    let .ok i := h[1]!.getNat? | throwError "invalid column"
    let .ok j := h[2]!.getNat? | throwError "invalid column"
    let .ok bounds := h[3]!.getArr? >>= (·.mapM decimal) | throwError "invalid bounds"
    let x := args[i]!
    let y := args[j]!
    let a ← integerSyntax bounds[0]!
    let b ← integerSyntax bounds[1]!
    let c ← integerSyntax bounds[2]!
    let d ← integerSyntax bounds[3]!
    evalTactic (← `(tactic| try have := RuleCert.product_box $x $y $a $b $c $d (by omega) (by omega)))
  evalTactic (← `(tactic| omega))

end TsSolver
open scoped TsSolver
