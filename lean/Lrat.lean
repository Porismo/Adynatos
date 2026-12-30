/- Kernel-checked LRAT (RUP + deletion) unsatisfiability verifier.
   No native_decide and no extra axioms: `lrat_unsat` is proved directly from
   Lean's core definitions and checked via `decide +kernel`. -/
namespace Adynatos.Lrat

abbrev Lit := Int

def evalLit (α : Nat → Bool) (l : Lit) : Bool :=
  if 0 < l then α l.natAbs else !α l.natAbs

def evalClause (α : Nat → Bool) (c : List Lit) : Bool :=
  c.any (evalLit α)

def evalFormula (α : Nat → Bool) (f : List (List Lit)) : Bool :=
  f.all (evalClause α)

theorem evalLit_neg (α : Nat → Bool) {l : Int} (hl : l ≠ 0) :
    evalLit α (-l) = !evalLit α l := by
  unfold evalLit
  rw [Int.natAbs_neg]
  by_cases h : 0 < l
  · have h2 : ¬ 0 < -l := by omega
    simp only [h, h2, ↓reduceIte]
  · have h2 : 0 < -l := by omega
    simp only [h, h2, ↓reduceIte, Bool.not_not]

def lookup : List (Nat × List Lit) → Nat → Option (List Lit)
  | [], _ => none
  | (k, c) :: rest, id => if k == id then some c else lookup rest id

/-- Scan a clause against currently implied literals `assumps`.
    Returns `some none` on conflict, `some (some u)` on unit `u`, and `none` otherwise. -/
def scanClause (assumps : List Lit) : List Lit → Option (Option Lit)
  | [] => some none
  | l :: ls =>
    if l == 0 then none
    else if assumps.contains (-l) then scanClause assumps ls
    else if ls.all (fun x => x != 0 && assumps.contains (-x)) then some (some l)
    else none

/-- Verify a Reverse Unit Propagation (RUP) derivation using explicit clause-ID hints. -/
def checkRup (db : List (Nat × List Lit)) (assumps : List Lit) : List Nat → Bool
  | [] => false
  | hid :: rest =>
    match lookup db hid with
    | none => false
    | some c =>
      match scanClause assumps c with
      | none => false
      | some none => true
      | some (some u) => checkRup db (u :: assumps) rest

inductive Step where
  | add (id : Nat) (clause : List Lit) (hints : List Nat)
  | del (ids : List Nat)
  deriving Repr, DecidableEq

def initDb : List (List Lit) → Nat → List (Nat × List Lit)
  | [], _ => []
  | c :: cs, start => (start, c) :: initDb cs (start + 1)

def checkSteps (db : List (Nat × List Lit)) : List Step → Bool
  | [] => false
  | .del ids :: rest => checkSteps (db.filter fun p => !ids.contains p.1) rest
  | .add id c hints :: rest =>
    if c.all (· != 0) && checkRup db (c.map (-·)) hints then
      if c.isEmpty then true
      else checkSteps ((id, c) :: db) rest
    else false

def checkLrat (f : List (List Lit)) (steps : List Step) : Bool :=
  checkSteps (initDb f 1) steps

private def ValidDb (α : Nat → Bool) (db : List (Nat × List Lit)) : Prop :=
  ∀ id c, (id, c) ∈ db → evalClause α c = true

private def ValidAssump (α : Nat → Bool) (assumps : List Lit) : Prop :=
  ∀ l ∈ assumps, evalLit α l = true

private theorem lookup_mem {db : List (Nat × List Lit)} {id : Nat} {c : List Lit}
    (h : lookup db id = some c) : (id, c) ∈ db := by
  induction db with
  | nil => simp [lookup] at h
  | cons hd tl ih =>
    rcases hd with ⟨k, d⟩
    simp only [lookup] at h
    by_cases hk : (k == id) = true
    · simp only [hk, ↓reduceIte, Option.some.injEq] at h
      have keq : k = id := beq_iff_eq.mp hk
      subst keq; subst h
      exact List.mem_cons_self
    · simp only [hk, Bool.false_eq_true, ↓reduceIte] at h
      exact List.mem_cons_of_mem _ (ih h)

private theorem lit_false_of_neg_mem {α : Nat → Bool} {assumps : List Lit}
    (ha : ValidAssump α assumps) {l : Lit} (hl : l ≠ 0) (hmem : assumps.contains (-l) = true) :
    evalLit α l = false := by
  have hm : -l ∈ assumps := List.contains_iff_mem.mp hmem
  have hv := ha (-l) hm
  rw [evalLit_neg α hl] at hv
  cases h : evalLit α l <;> simp [h] at hv ⊢

private theorem all_false_of_all_neg {α : Nat → Bool} {assumps : List Lit}
    (ha : ValidAssump α assumps) {ls : List Lit}
    (hall : ls.all (fun x => x != 0 && assumps.contains (-x)) = true) :
    evalClause α ls = false := by
  induction ls with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.all_cons, Bool.and_eq_true, bne_iff_ne, ne_eq] at hall
    have hx := lit_false_of_neg_mem ha hall.1.1 hall.1.2
    unfold evalClause
    simp only [List.any_cons, hx, Bool.false_or]
    exact ih hall.2

private theorem scanClause_conflict {α : Nat → Bool} {assumps c : List Lit}
    (ha : ValidAssump α assumps) (hc : evalClause α c = true)
    (hs : scanClause assumps c = some none) : False := by
  induction c with
  | nil => simp [evalClause] at hc
  | cons l ls ih =>
    simp only [scanClause] at hs
    split at hs
    · contradiction
    · next hnz =>
      split at hs
      · next hneg =>
        have hl : evalLit α l = false := lit_false_of_neg_mem ha (by simpa using hnz) hneg
        simp only [evalClause, List.any_cons, hl, Bool.false_or] at hc
        exact ih hc hs
      · split at hs <;> simp at hs

private theorem scanClause_unit {α : Nat → Bool} {assumps c : List Lit} {u : Lit}
    (ha : ValidAssump α assumps) (hc : evalClause α c = true)
    (hs : scanClause assumps c = some (some u)) : evalLit α u = true := by
  induction c with
  | nil => simp [scanClause] at hs
  | cons l ls ih =>
    simp only [scanClause] at hs
    split at hs
    · contradiction
    · next hnz =>
      split at hs
      · next hneg =>
        have hl : evalLit α l = false := lit_false_of_neg_mem ha (by simpa using hnz) hneg
        simp only [evalClause, List.any_cons, hl, Bool.false_or] at hc
        exact ih hc hs
      · split at hs
        · next hall =>
          simp only [Option.some.injEq] at hs
          subst hs
          have htail := all_false_of_all_neg ha hall
          simp only [evalClause, List.any_cons] at hc
          change (evalLit α l || evalClause α ls) = true at hc
          rw [htail, Bool.or_false] at hc
          exact hc
        · contradiction

private theorem checkRup_sound {α : Nat → Bool} {db : List (Nat × List Lit)}
    {assumps : List Lit} {hints : List Nat}
    (hdb : ValidDb α db) (ha : ValidAssump α assumps)
    (hok : checkRup db assumps hints = true) : False := by
  induction hints generalizing assumps with
  | nil => simp [checkRup] at hok
  | cons hid rest ih =>
    simp only [checkRup] at hok
    cases hlook : lookup db hid with
    | none => simp [hlook] at hok
    | some c =>
      simp only [hlook] at hok
      have hc := hdb hid c (lookup_mem hlook)
      cases hs : scanClause assumps c with
      | none => simp [hs] at hok
      | some res =>
        simp only [hs] at hok
        cases res with
        | none => exact scanClause_conflict ha hc hs
        | some u =>
          have hu := scanClause_unit ha hc hs
          have ha' : ValidAssump α (u :: assumps) := by
            intro l hl
            rcases List.mem_cons.mp hl with rfl | hl
            · exact hu
            · exact ha l hl
          exact ih ha' hok

private theorem rup_entails {α : Nat → Bool} {db : List (Nat × List Lit)}
    {c : List Lit} {hints : List Nat}
    (hdb : ValidDb α db) (hnz : c.all (· != 0) = true)
    (hok : checkRup db (c.map (-·)) hints = true) : evalClause α c = true := by
  cases h : evalClause α c with
  | true => rfl
  | false =>
    exfalso
    refine checkRup_sound hdb ?_ hok
    intro l hl
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hl
    have hxn : x ≠ 0 := by
      have := List.all_eq_true.mp hnz x hx
      simpa using this
    have hxf : evalLit α x = false := by
      cases hxval : evalLit α x with
      | false => rfl
      | true =>
        have htrue : evalClause α c = true := List.any_eq_true.mpr ⟨x, hx, hxval⟩
        rw [h] at htrue
        contradiction
    rw [evalLit_neg α hxn, hxf]
    rfl

private theorem checkSteps_sound {α : Nat → Bool} {db : List (Nat × List Lit)}
    {steps : List Step} (hdb : ValidDb α db) (hok : checkSteps db steps = true) : False := by
  induction steps generalizing db with
  | nil => simp [checkSteps] at hok
  | cons st rest ih =>
    cases st with
    | del ids =>
      simp only [checkSteps] at hok
      refine ih (fun id c hm => hdb id c (List.mem_filter.mp hm).1) hok
    | add id c hints =>
      simp only [checkSteps] at hok
      split at hok
      · next hcond =>
        simp only [Bool.and_eq_true] at hcond
        have hc := rup_entails hdb hcond.1 hcond.2
        split at hok
        · next hemp =>
          cases c with
          | nil => simp [evalClause] at hc
          | cons _ _ => simp at hemp
        · refine ih ?_ hok
          intro k d hm
          rcases List.mem_cons.mp hm with h1 | h2
          · cases h1; exact hc
          · exact hdb k d h2
      · contradiction

private theorem validDb_initDb {α : Nat → Bool} {f : List (List Lit)} {start : Nat}
    (hf : evalFormula α f = true) : ValidDb α (initDb f start) := by
  induction f generalizing start with
  | nil => intro _ _ h; simp [initDb] at h
  | cons c cs ih =>
    simp only [evalFormula, List.all_cons, Bool.and_eq_true] at hf
    intro id d h
    simp only [initDb, List.mem_cons] at h
    rcases h with ⟨_, rfl⟩ | h
    · exact hf.1
    · exact ih hf.2 id d h

/-- Main LRAT soundness theorem: any formula accepted by `checkLrat` is unsatisfiable. -/
theorem lrat_unsat (f : List (List Lit)) (steps : List Step)
    (ok : checkLrat f steps = true) : ∀ α : Nat → Bool, ¬ evalFormula α f := by
  intro α hf
  exact checkSteps_sound (validDb_initDb hf) ok

/-- Helper to build `evalFormula α f = true` clause by clause in emitted proofs. -/
theorem evalFormula_nil (α : Nat → Bool) : evalFormula α [] = true := rfl

theorem evalFormula_cons {α : Nat → Bool} {c : List Lit} {cs : List (List Lit)}
    (hc : evalClause α c = true) (hcs : evalFormula α cs = true) :
    evalFormula α (c :: cs) = true := by
  unfold evalFormula
  simp only [List.all_cons, hc, Bool.true_and]
  exact hcs

end Adynatos.Lrat
