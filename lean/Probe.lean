import AdynatosRules
open Lean Meta Elab Command Adynatos
set_option maxHeartbeats 0
set_option maxRecDepth 8192
run_cmd do
  let b := book.getState (← getEnv)
  let mut names : Std.HashSet Name := {}
  let mut dirs : Std.HashSet Nat := {}
  for (k,_) in b.focused.values do
    names := names.insert b.rules[k]!.name
    dirs := dirs.insert k
  logInfo m!"Anchored {names.size} {dirs.size}"
/-- Reify only polynomials in quantified integers. Opaque terms and
    non-polynomial hypotheses stay available to the ordinary search. -/
private def tree (xs : Array Expr) : Residues.Form Expr → Option Json
  | .atom x => do
    let i ← xs.idxOf? x
    return .arr #[.str "var",toJson i]
  | .lit n => some (toJson n)
  | .add a b => do return .arr #[.str "+",← tree xs a,← tree xs b]
  | .sub a b => do return .arr #[.str "-",← tree xs a,← tree xs b]
  | .mul a b => do return .arr #[.str "*",← tree xs a,← tree xs b]
  | .neg a => do return .arr #[.str "-",toJson 0,← tree xs a]
  | .pow a n => do return .arr #[.str "^",← tree xs a,toJson n]
  | .var _ => none

/-- Extract a finite integer disjunction `v = c1 ∨ v = c2 ∨ ...` for one binder. -/
private partial def finiteDisj (xs : Array Expr) (e : Expr) : MetaM (Option (Nat × Array Int)) := do
  if e.isAppOfArity ``Or 2 then
    let some (i1, vs1) ← finiteDisj xs e.appFn!.appArg! | return none
    let some (i2, vs2) ← finiteDisj xs e.appArg! | return none
    if i1 == i2 then return some (i1, vs1 ++ vs2) else return none
  let some (α, l, r) := e.eq? | return none
  unless α.isConstOf ``Int do return none
  if let some i := xs.idxOf? l then
    if let some n ← getIntValue? r then return some (i, #[n])
  if let some i := xs.idxOf? r then
    if let some n ← getIntValue? l then return some (i, #[n])
  return none

/-- Extract a conjunction of integer equalities `p1 = 0 ∧ p2 = 0 ∧ ...` (from `¬ (...)`). -/
private partial def zeroConj (xs : Array Expr) (e : Expr) : MetaM (Option (Array Json)) := do
  if e.isAppOfArity ``And 2 then
    let some a ← zeroConj xs e.appFn!.appArg! | return none
    let some b ← zeroConj xs e.appArg! | return none
    return some (a ++ b)
  let some (α, l, r) := e.eq? | return none
  unless α.isConstOf ``Int do return none
  let some p := tree xs (.sub (← Residues.reflectInt l 32) (← Residues.reflectInt r 32)) | return none
  return some #[p]

elab "#polynomials " tag:str " : " t:term : command => do
  let row ← liftTermElabM do
    let ty ← Term.elabType t
    Term.synthesizeSyntheticMVarsNoPostponing
    forallTelescope (← instantiateMVars ty) fun xs body => do
      let mut allRead := body.isConstOf ``False
      let mut rows := #[]
      let mut divs := #[]
      let mut ineqs := #[]
      let mut diseqs := #[]
      let mut nonzeros := #[]
      let mut disjs := #[]
      let mut intVars := #[]
      for i in [:xs.size] do
        let h := xs[i]!
        let hyp ← inferType h
        if hyp.isConstOf ``Int then
          intVars := intVars.push (toJson i)
          continue
        if hyp.isAppOfArity ``Dvd.dvd 4 && hyp.getAppArgs[0]!.isConstOf ``Int then
          allRead := false
          if let some lhs := tree xs (← Residues.reflectInt hyp.appFn!.appArg! 32) then
            if let some rhs := tree xs (← Residues.reflectInt hyp.appArg! 32) then
              divs := divs.push (Json.arr #[lhs,rhs])
          continue
        if let some (α,l,r) := hyp.eq? then
          if α.isConstOf ``Int then
            if let some p := tree xs (.sub (← Residues.reflectInt l 32) (← Residues.reflectInt r 32)) then
              rows := rows.push p
            else
              allRead := false
          else
            allRead := false
          continue
        if hyp.isAppOfArity ``LE.le 4 && hyp.getAppArgs[0]!.isConstOf ``Int then
          let l := hyp.appFn!.appArg!
          let r := hyp.appArg!
          if let some p := tree xs (.sub (← Residues.reflectInt r 32) (← Residues.reflectInt l 32)) then
            ineqs := ineqs.push (Json.mkObj [("poly", p), ("strict", toJson false), ("hyp", toJson i)])
          else
            allRead := false
          continue
        if hyp.isAppOfArity ``LT.lt 4 && hyp.getAppArgs[0]!.isConstOf ``Int then
          let l := hyp.appFn!.appArg!
          let r := hyp.appArg!
          if let some p := tree xs (.sub (← Residues.reflectInt r 32) (← Residues.reflectInt l 32)) then
            ineqs := ineqs.push (Json.mkObj [("poly", p), ("strict", toJson true), ("hyp", toJson i)])
          else
            allRead := false
          continue
        if hyp.isAppOfArity ``GE.ge 4 && hyp.getAppArgs[0]!.isConstOf ``Int then
          let l := hyp.appFn!.appArg!
          let r := hyp.appArg!
          if let some p := tree xs (.sub (← Residues.reflectInt l 32) (← Residues.reflectInt r 32)) then
            ineqs := ineqs.push (Json.mkObj [("poly", p), ("strict", toJson false), ("hyp", toJson i)])
          else
            allRead := false
          continue
        if hyp.isAppOfArity ``GT.gt 4 && hyp.getAppArgs[0]!.isConstOf ``Int then
          let l := hyp.appFn!.appArg!
          let r := hyp.appArg!
          if let some p := tree xs (.sub (← Residues.reflectInt l 32) (← Residues.reflectInt r 32)) then
            ineqs := ineqs.push (Json.mkObj [("poly", p), ("strict", toJson true), ("hyp", toJson i)])
          else
            allRead := false
          continue
        if hyp.isAppOfArity ``Ne 3 && hyp.getAppArgs[0]!.isConstOf ``Int then
          let l := hyp.appFn!.appArg!
          let r := hyp.appArg!
          if let some p := tree xs (.sub (← Residues.reflectInt l 32) (← Residues.reflectInt r 32)) then
            diseqs := diseqs.push (Json.mkObj [("poly", p), ("hyp", toJson i)])
          else
            allRead := false
          continue
        if let some neg ← matchNot? hyp then
          if let some (α,l,r) := neg.eq? then
            if α.isConstOf ``Int then
              if let some p := tree xs (.sub (← Residues.reflectInt l 32) (← Residues.reflectInt r 32)) then
                diseqs := diseqs.push (Json.mkObj [("poly", p), ("hyp", toJson i)])
              else
                allRead := false
            else
              allRead := false
            continue
          if neg.isAppOfArity ``And 2 then
            if let some ps ← zeroConj xs neg then
              nonzeros := nonzeros.push (Json.mkObj [("polys", toJson ps), ("hyp", toJson i)])
            else
              allRead := false
            continue
          allRead := false
          continue
        if hyp.isAppOfArity ``Or 2 then
          if let some (vi, vs) ← finiteDisj xs hyp then
            disjs := disjs.push (Json.mkObj [("var", toJson vi), ("values", toJson vs), ("hyp", toJson i)])
          else
            allRead := false
          continue
        allRead := false
      return Json.mkObj [
        ("id", toJson tag.getString),
        ("all_read", toJson allRead),
        ("polynomials", toJson rows),
        ("divides", toJson divs),
        ("inequalities", toJson ineqs),
        ("disequalities", toJson diseqs),
        ("nonzeros", toJson nonzeros),
        ("disjunctions", toJson disjs),
        ("int_vars", toJson intVars)
      ]
  logInfo m!"POLYNOMIALS {row.compress}"

elab "#probe " tag:str d:num seed:(adynatosSeed)* " : " t:term : command => do
  let extra := seed.map readSeed
  let ty ← liftTermElabM do
    let ty ← Term.elabType t
    Term.synthesizeSyntheticMVarsNoPostponing
    instantiateMVars ty
  let mut route : Option (Array String × String) := none
  let mut found := 0
  let tryDepth := fun (i : Nat) (shared : Bool) => liftTermElabM do
    let g ← mkFreshExprMVar ty
    let some names ← solve g.mvarId! i shared extra | return none
    let pf ← instantiateMVars g
    if pf.hasMVar then throwError "unresolved arguments"
    -- Make the proposition explicit so a printed decision can be elaborated alone.
    let rendered := pf.replace fun e =>
      if e.isAppOfArity ``of_decide_eq_true 3 then
        some (.letE `checked e.getAppArgs[0]! e (.bvar 0) true)
      else none
    let pretty ← withOptions (fun opts =>
      (opts.setBool `pp.proofs true).setBool `pp.letVarTypes true) (ppExpr rendered)
    return some (names, pretty.pretty)
  -- Law 6: try depth 1 with `shared := false` first (preserving clean `Residues.refute?`
  -- term proofs); if Python supplied a multi-hypothesis seed that needs `grindFact?`, try
  -- `shared := true` at depth 1 next instead of wasting depths 2..d-1 grinding the book.
  if !extra.isEmpty then
    route ← tryDepth 1 (d.getNat == 1)
    if route.isSome then
      found := 1
    else if d.getNat > 1 then
      route ← tryDepth 1 true
      if route.isSome then
        found := 1
  if route.isNone then
    for i in [1:d.getNat+1] do
      if !extra.isEmpty && i == 1 then continue
      route ← tryDepth i (i == d.getNat)
      if route.isSome then
        found := i
        break
  let row := Json.mkObj [("id",toJson tag.getString),("depth",toJson found),("used",toJson (route.map Prod.fst)),
                         ("term",toJson (route.map Prod.snd))]
  logInfo m!"ADYNATOS {row.compress}"
