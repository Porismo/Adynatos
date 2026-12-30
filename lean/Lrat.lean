/- Kernel-checked LRAT (RUP + deletion) unsatisfiability verifier.
   No native_decide and no extra axioms: `lrat_unsat` is proved directly from
   Lean's core definitions and checked via `decide +kernel`.

   Uses a structurally recursive binary radix trie (`Trie`) for O(log n)
   kernel-reduced clause lookup, deletion, and unit-assumption tracking,
   plus Boyer-Moore parameterized clause-satisfaction lemmas for bounded
   integer encodings (zero `simp_all`, zero exponential `by_cases`). -/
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

/-- Structurally recursive binary radix trie indexed by `Nat` (LSB-first). -/
inductive Trie (α : Type) where
  | empty
  | node (val : Option α) (even odd : Trie α)

def Trie.get : Trie α → Nat → Option α
  | .empty, _ => none
  | .node v e o, k =>
    if k == 0 then v
    else if k % 2 == 0 then Trie.get e (k / 2)
    else Trie.get o (k / 2)

def Trie.setAux : Nat → Trie α → Nat → Option α → Trie α
  | 0, t, _, _ => t
  | fuel + 1, .empty, k, x =>
    if k == 0 then .node x .empty .empty
    else if k % 2 == 0 then .node none (Trie.setAux fuel .empty (k / 2) x) .empty
    else .node none .empty (Trie.setAux fuel .empty (k / 2) x)
  | fuel + 1, .node v e o, k, x =>
    if k == 0 then .node x e o
    else if k % 2 == 0 then .node v (Trie.setAux fuel e (k / 2) x) o
    else .node v e (Trie.setAux fuel o (k / 2) x)

def Trie.insert (t : Trie α) (k : Nat) (v : α) : Trie α :=
  t.setAux 24 k (some v)

def Trie.erase (t : Trie α) (k : Nat) : Trie α :=
  t.setAux 24 k none

def litKey (l : Lit) : Nat :=
  if 0 < l then 2 * l.natAbs else 2 * l.natAbs + 1

def assumpsInsert (a : Trie Unit) (l : Lit) : Trie Unit :=
  a.setAux 24 (litKey l) (some ())

def assumpsMem (a : Trie Unit) (l : Lit) : Bool :=
  (a.get (litKey l)).isSome

def initAssumps : List Lit → Trie Unit
  | [] => .empty
  | l :: ls => assumpsInsert (initAssumps ls) (-l)

/-- Scan a clause against currently implied literals `assumps`.
    Returns `some none` on conflict, `some (some u)` on unit `u`, and `none` otherwise. -/
def scanClause (assumps : Trie Unit) : List Lit → Option (Option Lit)
  | [] => some none
  | l :: ls =>
    if l == 0 then none
    else if assumpsMem assumps (-l) then scanClause assumps ls
    else if ls.all (fun x => x != 0 && assumpsMem assumps (-x)) then some (some l)
    else none

/-- Verify a Reverse Unit Propagation (RUP) derivation using explicit clause-ID hints. -/
def checkRup (db : Trie (List Lit)) (assumps : Trie Unit) : List Nat → Bool
  | [] => false
  | hid :: rest =>
    match db.get hid with
    | none => false
    | some c =>
      match scanClause assumps c with
      | none => false
      | some none => true
      | some (some u) => checkRup db (assumpsInsert assumps u) rest

inductive Step where
  | add (id : Nat) (clause : List Lit) (hints : List Nat)
  | del (ids : List Nat)
  deriving Repr, DecidableEq

def initDbAux : Trie (List Lit) → List (List Lit) → Nat → Trie (List Lit)
  | acc, [], _ => acc
  | acc, c :: cs, start => initDbAux (acc.insert start c) cs (start + 1)

def delIds : Trie (List Lit) → List Nat → Trie (List Lit)
  | db, [] => db
  | db, id :: rest => delIds (db.erase id) rest

def checkSteps (db : Trie (List Lit)) : List Step → Bool
  | [] => false
  | .del ids :: rest => checkSteps (delIds db ids) rest
  | .add id c hints :: rest =>
    if c.all (· != 0) && checkRup db (initAssumps c) hints then
      if c.isEmpty then true
      else checkSteps (db.insert id c) rest
    else false

def checkLrat (f : List (List Lit)) (steps : List Step) : Bool :=
  checkSteps (initDbAux .empty f 1) steps

private theorem Trie.get_setAux {α : Type} (fuel : Nat) (t : Trie α) (k : Nat) (x : Option α)
    (k' : Nat) (d : α) (h : (t.setAux fuel k x).get k' = some d) :
    (k' = k ∧ x = some d) ∨ t.get k' = some d := by
  induction fuel generalizing t k k' with
  | zero => exact Or.inr h
  | succ fuel ih =>
    cases t with
    | empty =>
      simp only [Trie.setAux] at h
      by_cases hk0 : (k == 0) = true
      · simp only [hk0, ↓reduceIte, Trie.get] at h
        have hkeq : k = 0 := beq_iff_eq.mp hk0
        by_cases hk'0 : (k' == 0) = true
        · simp only [hk'0, ↓reduceIte] at h
          exact Or.inl ⟨by rw [beq_iff_eq.mp hk'0, hkeq], h⟩
        · simp only [hk'0, Bool.false_eq_true, ↓reduceIte] at h
          split at h <;> simp at h
      · simp only [hk0, Bool.false_eq_true, ↓reduceIte] at h
        have hkne : k ≠ 0 := fun hz => hk0 (beq_iff_eq.mpr hz)
        by_cases hkm : (k % 2 == 0) = true
        · simp only [hkm, ↓reduceIte, Trie.get] at h
          have hkm0 : k % 2 = 0 := beq_iff_eq.mp hkm
          by_cases hk'0 : (k' == 0) = true
          · simp only [hk'0, ↓reduceIte] at h; contradiction
          · simp only [hk'0, Bool.false_eq_true, ↓reduceIte] at h
            by_cases hk'm : (k' % 2 == 0) = true
            · simp only [hk'm, ↓reduceIte] at h
              have hk'm0 : k' % 2 = 0 := beq_iff_eq.mp hk'm
              rcases ih .empty (k / 2) (k' / 2) h with ⟨hq, hx⟩ | hem
              · exact Or.inl ⟨by omega, hx⟩
              · simp [Trie.get] at hem
            · simp only [hk'm, Bool.false_eq_true, ↓reduceIte] at h
              contradiction
        · simp only [hkm, Bool.false_eq_true, ↓reduceIte, Trie.get] at h
          have hkm1 : k % 2 = 1 := by
            have : k % 2 ≠ 0 := fun hz => hkm (beq_iff_eq.mpr hz)
            omega
          by_cases hk'0 : (k' == 0) = true
          · simp only [hk'0, ↓reduceIte] at h; contradiction
          · simp only [hk'0, Bool.false_eq_true, ↓reduceIte] at h
            by_cases hk'm : (k' % 2 == 0) = true
            · simp only [hk'm, ↓reduceIte] at h; contradiction
            · simp only [hk'm, Bool.false_eq_true, ↓reduceIte] at h
              have hk'm1 : k' % 2 = 1 := by
                have : k' % 2 ≠ 0 := fun hz => hk'm (beq_iff_eq.mpr hz)
                omega
              rcases ih .empty (k / 2) (k' / 2) h with ⟨hq, hx⟩ | hem
              · exact Or.inl ⟨by omega, hx⟩
              · simp [Trie.get] at hem
    | node v e o =>
      simp only [Trie.setAux] at h
      by_cases hk0 : (k == 0) = true
      · simp only [hk0, ↓reduceIte, Trie.get] at h
        have hkeq : k = 0 := beq_iff_eq.mp hk0
        by_cases hk'0 : (k' == 0) = true
        · simp only [hk'0, ↓reduceIte] at h
          exact Or.inl ⟨by rw [beq_iff_eq.mp hk'0, hkeq], h⟩
        · simp only [hk'0, Bool.false_eq_true, ↓reduceIte] at h
          exact Or.inr (by simp only [Trie.get, hk'0, Bool.false_eq_true, ↓reduceIte]; exact h)
      · simp only [hk0, Bool.false_eq_true, ↓reduceIte] at h
        by_cases hkm : (k % 2 == 0) = true
        · simp only [hkm, ↓reduceIte, Trie.get] at h
          have hkm0 : k % 2 = 0 := beq_iff_eq.mp hkm
          by_cases hk'0 : (k' == 0) = true
          · simp only [hk'0, ↓reduceIte] at h
            exact Or.inr (by simp only [Trie.get, hk'0, ↓reduceIte]; exact h)
          · simp only [hk'0, Bool.false_eq_true, ↓reduceIte] at h
            by_cases hk'm : (k' % 2 == 0) = true
            · simp only [hk'm, ↓reduceIte] at h
              have hk'm0 : k' % 2 = 0 := beq_iff_eq.mp hk'm
              rcases ih e (k / 2) (k' / 2) h with ⟨hq, hx⟩ | he
              · exact Or.inl ⟨by omega, hx⟩
              · exact Or.inr (by simp only [Trie.get, hk'0, hk'm, Bool.false_eq_true, ↓reduceIte]; exact he)
            · simp only [hk'm, Bool.false_eq_true, ↓reduceIte] at h
              exact Or.inr (by simp only [Trie.get, hk'0, hk'm, Bool.false_eq_true, ↓reduceIte]; exact h)
        · simp only [hkm, Bool.false_eq_true, ↓reduceIte, Trie.get] at h
          have hkm1 : k % 2 = 1 := by
            have : k % 2 ≠ 0 := fun hz => hkm (beq_iff_eq.mpr hz)
            omega
          by_cases hk'0 : (k' == 0) = true
          · simp only [hk'0, ↓reduceIte] at h
            exact Or.inr (by simp only [Trie.get, hk'0, ↓reduceIte]; exact h)
          · simp only [hk'0, Bool.false_eq_true, ↓reduceIte] at h
            by_cases hk'm : (k' % 2 == 0) = true
            · simp only [hk'm, ↓reduceIte] at h
              exact Or.inr (by simp only [Trie.get, hk'0, hk'm, Bool.false_eq_true, ↓reduceIte]; exact h)
            · simp only [hk'm, Bool.false_eq_true, ↓reduceIte] at h
              have hk'm1 : k' % 2 = 1 := by
                have : k' % 2 ≠ 0 := fun hz => hk'm (beq_iff_eq.mpr hz)
                omega
              rcases ih o (k / 2) (k' / 2) h with ⟨hq, hx⟩ | ho
              · exact Or.inl ⟨by omega, hx⟩
              · exact Or.inr (by simp only [Trie.get, hk'0, hk'm, Bool.false_eq_true, ↓reduceIte]; exact ho)

private theorem litKey_inj {l1 l2 : Int} (heq : litKey l1 = litKey l2) : l1 = l2 := by
  unfold litKey at heq
  by_cases p1 : 0 < l1 <;> by_cases p2 : 0 < l2
  · simp only [p1, p2, ↓reduceIte] at heq
    have hna : l1.natAbs = l2.natAbs := by omega
    have h1' : (l1.natAbs : Int) = l1 := Int.natAbs_of_nonneg (by omega)
    have h2' : (l2.natAbs : Int) = l2 := Int.natAbs_of_nonneg (by omega)
    omega
  · simp only [p1, p2, ↓reduceIte] at heq; omega
  · simp only [p1, p2, ↓reduceIte] at heq; omega
  · simp only [p1, p2, ↓reduceIte] at heq
    have hna : l1.natAbs = l2.natAbs := by omega
    have h1' : (l1.natAbs : Int) = -l1 := Int.ofNat_natAbs_of_nonpos (by omega)
    have h2' : (l2.natAbs : Int) = -l2 := Int.ofNat_natAbs_of_nonpos (by omega)
    omega

private def ValidDb (α : Nat → Bool) (db : Trie (List Lit)) : Prop :=
  ∀ id c, db.get id = some c → evalClause α c = true

private def ValidAssump (α : Nat → Bool) (assumps : Trie Unit) : Prop :=
  ∀ l : Lit, l ≠ 0 → assumps.get (litKey l) = some () → evalLit α l = true

private theorem validAssump_insert {α : Nat → Bool} {assumps : Trie Unit} {u : Lit}
    (ha : ValidAssump α assumps) (huv : evalLit α u = true) :
    ValidAssump α (assumpsInsert assumps u) := by
  intro l hl hget
  rcases Trie.get_setAux 24 assumps (litKey u) (some ()) (litKey l) () hget with ⟨hk, _⟩ | hold
  · rw [litKey_inj hk]; exact huv
  · exact ha l hl hold

private theorem lit_false_of_neg_mem {α : Nat → Bool} {assumps : Trie Unit}
    (ha : ValidAssump α assumps) {l : Lit} (hl : l ≠ 0) (hmem : assumpsMem assumps (-l) = true) :
    evalLit α l = false := by
  unfold assumpsMem at hmem
  cases hg : assumps.get (litKey (-l)) with
  | none => simp [hg] at hmem
  | some u =>
    cases u
    have hnl : (-l : Int) ≠ 0 := Int.neg_ne_zero.mpr hl
    have hv := ha (-l) hnl hg
    rw [evalLit_neg α hl] at hv
    cases h : evalLit α l <;> simp [h] at hv ⊢

private theorem all_false_of_all_neg {α : Nat → Bool} {assumps : Trie Unit}
    (ha : ValidAssump α assumps) {ls : List Lit}
    (hall : ls.all (fun x => x != 0 && assumpsMem assumps (-x)) = true) :
    evalClause α ls = false := by
  induction ls with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.all_cons, Bool.and_eq_true, bne_iff_ne, ne_eq] at hall
    have hx := lit_false_of_neg_mem ha hall.1.1 hall.1.2
    unfold evalClause
    simp only [List.any_cons, hx, Bool.false_or]
    exact ih hall.2

private theorem scanClause_conflict {α : Nat → Bool} {assumps : Trie Unit} {c : List Lit}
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

private theorem scanClause_unit {α : Nat → Bool} {assumps : Trie Unit} {c : List Lit} {u : Lit}
    (ha : ValidAssump α assumps) (hc : evalClause α c = true)
    (hs : scanClause assumps c = some (some u)) : u ≠ 0 ∧ evalLit α u = true := by
  induction c with
  | nil => simp [scanClause] at hs
  | cons l ls ih =>
    simp only [scanClause] at hs
    split at hs
    · contradiction
    · next hnz =>
      have hlnz : l ≠ 0 := by simpa using hnz
      split at hs
      · next hneg =>
        have hl : evalLit α l = false := lit_false_of_neg_mem ha hlnz hneg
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
          exact ⟨hlnz, hc⟩
        · contradiction

private theorem checkRup_sound {α : Nat → Bool} {db : Trie (List Lit)}
    {assumps : Trie Unit} {hints : List Nat}
    (hdb : ValidDb α db) (ha : ValidAssump α assumps)
    (hok : checkRup db assumps hints = true) : False := by
  induction hints generalizing assumps with
  | nil => simp [checkRup] at hok
  | cons hid rest ih =>
    simp only [checkRup] at hok
    cases hlook : db.get hid with
    | none => simp [hlook] at hok
    | some c =>
      simp only [hlook] at hok
      have hc := hdb hid c hlook
      cases hs : scanClause assumps c with
      | none => simp [hs] at hok
      | some res =>
        simp only [hs] at hok
        cases res with
        | none => exact scanClause_conflict ha hc hs
        | some u =>
          have ⟨_, hu⟩ := scanClause_unit ha hc hs
          exact ih (validAssump_insert ha hu) hok

private theorem validAssump_init {α : Nat → Bool} {c : List Lit}
    (hnz : c.all (· != 0) = true) (hf : evalClause α c = false) :
    ValidAssump α (initAssumps c) := by
  induction c with
  | nil =>
    intro l _ h; simp [initAssumps, Trie.get] at h
  | cons x xs ih =>
    simp only [List.all_cons, Bool.and_eq_true, bne_iff_ne, ne_eq] at hnz
    simp only [evalClause, List.any_cons, Bool.or_eq_false_iff] at hf
    have hrest : ValidAssump α (initAssumps xs) := ih hnz.2 hf.2
    have hneg : evalLit α (-x) = true := by rw [evalLit_neg α hnz.1, hf.1]; rfl
    exact validAssump_insert hrest hneg

private theorem rup_entails {α : Nat → Bool} {db : Trie (List Lit)}
    {c : List Lit} {hints : List Nat}
    (hdb : ValidDb α db) (hnz : c.all (· != 0) = true)
    (hok : checkRup db (initAssumps c) hints = true) : evalClause α c = true := by
  cases h : evalClause α c with
  | true => rfl
  | false => exact (checkRup_sound hdb (validAssump_init hnz h) hok).elim

private theorem validDb_insert {α : Nat → Bool} {db : Trie (List Lit)} {id : Nat} {c : List Lit}
    (hdb : ValidDb α db) (hc : evalClause α c = true) : ValidDb α (db.insert id c) := by
  intro k d h
  rcases Trie.get_setAux 24 db id (some c) k d h with ⟨_, hcd⟩ | hold
  · cases hcd; exact hc
  · exact hdb k d hold

private theorem validDb_delIds {α : Nat → Bool} {db : Trie (List Lit)} {ids : List Nat}
    (hdb : ValidDb α db) : ValidDb α (delIds db ids) := by
  induction ids generalizing db with
  | nil => exact hdb
  | cons id rest ih =>
    apply ih
    intro k d h
    rcases Trie.get_setAux 24 db id none k d h with ⟨_, hnone⟩ | hold
    · cases hnone
    · exact hdb k d hold

private theorem checkSteps_sound {α : Nat → Bool} {db : Trie (List Lit)}
    {steps : List Step} (hdb : ValidDb α db) (hok : checkSteps db steps = true) : False := by
  induction steps generalizing db with
  | nil => simp [checkSteps] at hok
  | cons st rest ih =>
    cases st with
    | del ids =>
      simp only [checkSteps] at hok
      exact ih (validDb_delIds hdb) hok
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
        · exact ih (validDb_insert hdb hc) hok
      · contradiction

private theorem validDb_initDbAux {α : Nat → Bool} {acc : Trie (List Lit)} {f : List (List Lit)} {start : Nat}
    (hacc : ValidDb α acc) (hf : evalFormula α f = true) : ValidDb α (initDbAux acc f start) := by
  induction f generalizing acc start with
  | nil => exact hacc
  | cons c cs ih =>
    simp only [evalFormula, List.all_cons, Bool.and_eq_true] at hf
    exact ih (validDb_insert hacc hf.1) hf.2

/-- Main LRAT soundness theorem: any formula accepted by `checkLrat` is unsatisfiable. -/
theorem lrat_unsat (f : List (List Lit)) (steps : List Step)
    (ok : checkLrat f steps = true) : ∀ α : Nat → Bool, ¬ evalFormula α f := by
  intro α hf
  have hempty : ValidDb α .empty := fun _ _ h => by simp [Trie.get] at h
  exact checkSteps_sound (validDb_initDbAux hempty hf) ok

/-- Helper to build `evalFormula α f = true` clause by clause in emitted proofs. -/
theorem evalFormula_nil (α : Nat → Bool) : evalFormula α [] = true := rfl

theorem evalFormula_cons {α : Nat → Bool} {c : List Lit} {cs : List (List Lit)}
    (hc : evalClause α c = true) (hcs : evalFormula α cs = true) :
    evalFormula α (c :: cs) = true := by
  unfold evalFormula
  simp only [List.all_cons, hc, Bool.true_and]
  exact hcs

/-- Boyer-Moore domain-clause checker: discharges a positive clause once `x = a` holds. -/
theorem evalClause_pos_eq {α : Nat → Bool} {c : List Lit} {k : Nat} {x a : Int}
    (hk : 0 < k) (hm : (k : Lit) ∈ c) (hα : α k = decide (x = a)) (hx : x = a) :
    evalClause α c = true := by
  apply List.any_eq_true.mpr
  refine ⟨(k : Lit), hm, ?_⟩
  unfold evalLit
  have hp : (0 : Int) < (k : Int) := by omega
  simp only [hp, ↓reduceIte, Int.natAbs_natCast, hα, hx, decide_true]

/-- Boyer-Moore at-most-one clause checker (zero `by_cases`, zero `simp_all`). -/
theorem evalClause_amo {α : Nat → Bool} {x a1 a2 : Int} {k1 k2 : Nat}
    (h1 : 0 < k1) (h2 : 0 < k2) (hne : a1 ≠ a2)
    (hα1 : α k1 = decide (x = a1)) (hα2 : α k2 = decide (x = a2)) :
    evalClause α [-(k1 : Lit), -(k2 : Lit)] = true := by
  unfold evalClause evalLit
  have hn1 : ¬ (0 : Int) < -(k1 : Int) := by omega
  have hn2 : ¬ (0 : Int) < -(k2 : Int) := by omega
  simp only [List.any_cons, List.any_nil, Bool.or_false, hn1, hn2, ↓reduceIte,
    Int.natAbs_neg, Int.natAbs_natCast, hα1, hα2]
  by_cases hx : x = a1
  · subst hx; simp [hne]
  · simp [hx]

/-- Boyer-Moore recursive negative-literal clause checker (linear in arity, zero `simp_all`). -/
theorem evalClause_neg_cons {α : Nat → Bool} {x a : Int} {k : Nat} {rest : List Lit}
    (hk : 0 < k) (hα : α k = decide (x = a))
    (hrest : x = a → evalClause α rest = true) :
    evalClause α (-(k : Lit) :: rest) = true := by
  have hhead : evalLit α (-(k : Lit)) = !decide (x = a) := by
    unfold evalLit
    have hn : ¬ (0 : Int) < -(k : Int) := by omega
    simp only [hn, ↓reduceIte, Int.natAbs_neg, Int.natAbs_natCast, hα]
  change (evalLit α (-(k : Lit)) || evalClause α rest) = true
  rw [hhead]
  by_cases hx : x = a
  · rw [hrest hx]; simp
  · simp [hx]

theorem evalClause_neg_1 {α : Nat → Bool} {x a : Int} {k : Nat}
    (hk : 0 < k) (hα : α k = decide (x = a)) (himp : x = a → False) :
    evalClause α [-(k : Lit)] = true :=
  evalClause_neg_cons hk hα (fun hx => (himp hx).elim)

theorem evalClause_neg_2 {α : Nat → Bool} {x y a b : Int} {k1 k2 : Nat}
    (h1 : 0 < k1) (h2 : 0 < k2)
    (hα1 : α k1 = decide (x = a)) (hα2 : α k2 = decide (y = b))
    (himp : x = a → y = b → False) :
    evalClause α [-(k1 : Lit), -(k2 : Lit)] = true :=
  evalClause_neg_cons h1 hα1 (fun hx => evalClause_neg_1 h2 hα2 (himp hx))

theorem evalClause_neg_3 {α : Nat → Bool} {x y z a b c : Int} {k1 k2 k3 : Nat}
    (h1 : 0 < k1) (h2 : 0 < k2) (h3 : 0 < k3)
    (hα1 : α k1 = decide (x = a)) (hα2 : α k2 = decide (y = b)) (hα3 : α k3 = decide (z = c))
    (himp : x = a → y = b → z = c → False) :
    evalClause α [-(k1 : Lit), -(k2 : Lit), -(k3 : Lit)] = true :=
  evalClause_neg_cons h1 hα1 (fun hx => evalClause_neg_2 h2 h3 hα2 hα3 (himp hx))

end Adynatos.Lrat
