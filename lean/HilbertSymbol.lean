import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/- The Hilbert symbol of two nonzero integers at each place of ℚ, by its formulas
   (Serre, A Course in Arithmetic, Chapter III): at an odd prime p from the valuations and
   the Legendre symbols of the units, at 2 from the units modulo 8, at infinity from the
   signs. Each symbol is symmetric and multiplicative, so the product formula reduces to
   -1, 2 and the odd primes, where it is quadratic reciprocity and its two supplements.
   If a + b is a square the symbol of a and b is 1 at every place, and so a cofactor t
   with a * t = r^2 - b * c^2 has the symbol of a. Grechuk and Go (arXiv:2610.18916) use
   these facts for linked pairs of quadratic identities and for graphs of them. -/
namespace Adynatos.Hilbert

/-- The part of a prime to p. -/
noncomputable def unit (p : ℕ) (a : ℤ) : ℤ := a / (p : ℤ) ^ padicValInt p a

/-- The symbol at an odd prime p. -/
noncomputable def oddSym (p : ℕ) (a b : ℤ) : ℤ :=
  jacobiSym (-1) p ^ (padicValInt p a * padicValInt p b) *
    (jacobiSym (unit p a) p ^ padicValInt p b * jacobiSym (unit p b) p ^ padicValInt p a)

/-- -1 when both odd numbers are 3 modulo 4. -/
def quarter (u v : ℤ) : ℤ := if u % 4 = 3 ∧ v % 4 = 3 then -1 else 1

/-- 1 when the odd number is 1 or 7 modulo 8. -/
def eighth (u : ℤ) : ℤ := if u % 8 = 1 ∨ u % 8 = 7 then 1 else -1

/-- The symbol at 2. -/
noncomputable def twoSym (a b : ℤ) : ℤ :=
  quarter (unit 2 a) (unit 2 b) *
    (eighth (unit 2 a) ^ padicValInt 2 b * eighth (unit 2 b) ^ padicValInt 2 a)

/-- The symbol at infinity. -/
def realSym (a b : ℤ) : ℤ := if a < 0 ∧ b < 0 then -1 else 1

theorem unit_mul (p : ℕ) (a : ℤ) : (p : ℤ) ^ padicValInt p a * unit p a = a :=
  Int.mul_ediv_cancel' (padicValInt_dvd a)

theorem prime_ne_zero {p : ℕ} (hp : p.Prime) : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero

theorem not_dvd_one {p : ℕ} (hp : p.Prime) : ¬ (p : ℤ) ∣ 1 := fun h =>
  hp.ne_one (Nat.dvd_one.mp (Int.natCast_dvd_natCast.mp (by exact_mod_cast h)))

theorem not_dvd_neg_one {p : ℕ} (hp : p.Prime) : ¬ (p : ℤ) ∣ -1 := fun h =>
  not_dvd_one hp ((dvd_neg).mp h)

theorem prime_not_dvd {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (h : p ≠ q) : ¬ (p : ℤ) ∣ (q : ℤ) :=
  fun hd => h ((Nat.prime_dvd_prime_iff_eq hp hq).mp (Int.natCast_dvd_natCast.mp hd))

/-- A decomposition a = p^n * u with u prime to p gives the valuation and the unit. -/
theorem decomposed {p : ℕ} (hp : p.Prime) {a u : ℤ} {n : ℕ} (h : a = (p : ℤ) ^ n * u)
    (hu : ¬ (p : ℤ) ∣ u) : padicValInt p a = n ∧ unit p a = u := by
  have := Fact.mk hp
  have hp0 : (p : ℤ) ^ n ≠ 0 := pow_ne_zero n (prime_ne_zero hp)
  have hu0 : u ≠ 0 := by
    rintro rfl
    exact hu (dvd_zero _)
  have ha : a ≠ 0 := by
    rw [h]
    exact mul_ne_zero hp0 hu0
  have le : n ≤ padicValInt p a := by
    rcases (padicValInt_dvd_iff n a).mp ⟨u, h⟩ with h0 | h0
    · exact absurd h0 ha
    · exact h0
  have ge : padicValInt p a ≤ n := by
    by_contra hlt
    have hd : (p : ℤ) ^ (n + 1) ∣ a := (padicValInt_dvd_iff (n + 1) a).mpr (Or.inr (by omega))
    rw [h, pow_succ] at hd
    exact hu ((mul_dvd_mul_iff_left hp0).mp hd)
  have hv : padicValInt p a = n := le_antisymm ge le
  refine ⟨hv, ?_⟩
  rw [unit, hv, h]
  exact Int.mul_ediv_cancel_left u hp0

theorem unit_not_dvd {p : ℕ} (hp : p.Prime) {a : ℤ} (ha : a ≠ 0) : ¬ (p : ℤ) ∣ unit p a := by
  have := Fact.mk hp
  rintro ⟨k, hk⟩
  have h : (p : ℤ) ^ (padicValInt p a + 1) ∣ a := by
    refine ⟨k, ?_⟩
    calc a = (p : ℤ) ^ padicValInt p a * unit p a := (unit_mul p a).symm
      _ = (p : ℤ) ^ (padicValInt p a + 1) * k := by rw [hk]; ring
  rcases (padicValInt_dvd_iff _ a).mp h with h0 | h0
  · exact ha h0
  · omega

theorem val_mul {p : ℕ} (hp : p.Prime) {a b : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) :
    padicValInt p (a * b) = padicValInt p a + padicValInt p b ∧
      unit p (a * b) = unit p a * unit p b := by
  apply decomposed hp
  · calc a * b = ((p : ℤ) ^ padicValInt p a * unit p a) * ((p : ℤ) ^ padicValInt p b * unit p b) := by
          rw [unit_mul, unit_mul]
      _ = (p : ℤ) ^ (padicValInt p a + padicValInt p b) * (unit p a * unit p b) := by ring
  · intro h
    rcases (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd h with h | h
    · exact unit_not_dvd hp ha h
    · exact unit_not_dvd hp hb h

theorem val_unit {p : ℕ} (hp : p.Prime) {a : ℤ} (h : ¬ (p : ℤ) ∣ a) :
    padicValInt p a = 0 ∧ unit p a = a :=
  decomposed hp (by rw [pow_zero, one_mul]) h

theorem val_self {p : ℕ} (hp : p.Prime) : padicValInt p (p : ℤ) = 1 ∧ unit p (p : ℤ) = 1 :=
  decomposed hp (by rw [pow_one, mul_one]) (not_dvd_one hp)

theorem coprime {p : ℕ} (hp : p.Prime) {u : ℤ} (hu : ¬ (p : ℤ) ∣ u) : u.gcd p = 1 := by
  have h : p.Coprime u.natAbs :=
    (Nat.Prime.coprime_iff_not_dvd hp).mpr fun h => hu (Int.natCast_dvd.mpr h)
  show Nat.gcd u.natAbs (p : ℤ).natAbs = 1
  rw [Int.natAbs_natCast]
  exact Nat.Coprime.symm h

theorem jac_sq {p : ℕ} (hp : p.Prime) {u : ℤ} (hu : ¬ (p : ℤ) ∣ u) : jacobiSym u p ^ 2 = 1 :=
  jacobiSym.sq_one (coprime hp hu)

theorem jac_congr {p : ℕ} {u v : ℤ} (h : (p : ℤ) ∣ u - v) : jacobiSym u p = jacobiSym v p := by
  have e : v % (p : ℤ) = u % (p : ℤ) := (Int.modEq_iff_dvd.mpr h).eq
  rw [jacobiSym.mod_left u, jacobiSym.mod_left v, e]

theorem pow_even {x : ℤ} (h : x ^ 2 = 1) {n : ℕ} (hn : n % 2 = 0) : x ^ n = 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k := ⟨n / 2, by omega⟩
  rw [pow_mul, h, one_pow]

theorem pow_odd {x : ℤ} (h : x ^ 2 = 1) {n : ℕ} (hn : n % 2 = 1) : x ^ n = x := by
  obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k + 1 := ⟨n / 2, by omega⟩
  rw [pow_succ, pow_mul, h, one_pow, one_mul]

/-! The symbol at an odd prime. -/

theorem oddSym_comm (p : ℕ) (a b : ℤ) : oddSym p a b = oddSym p b a := by
  unfold oddSym
  rw [mul_comm (padicValInt p a) (padicValInt p b),
    mul_comm (jacobiSym (unit p a) p ^ padicValInt p b)]

theorem oddSym_mul {p : ℕ} (hp : p.Prime) {a a' : ℤ} (ha : a ≠ 0) (ha' : a' ≠ 0) (b : ℤ) :
    oddSym p (a * a') b = oddSym p a b * oddSym p a' b := by
  obtain ⟨hv, hu⟩ := val_mul hp ha ha'
  unfold oddSym
  rw [hv, hu, jacobiSym.mul_left]
  ring

theorem oddSym_sq {p : ℕ} (hp : p.Prime) {a b : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) :
    oddSym p a b * oddSym p a b = 1 := by
  have h1 : jacobiSym (-1) p ^ 2 = 1 := jac_sq hp (not_dvd_neg_one hp)
  have h2 := jac_sq hp (unit_not_dvd hp ha)
  have h3 := jac_sq hp (unit_not_dvd hp hb)
  unfold oddSym
  calc _ = (jacobiSym (-1) p ^ 2) ^ (padicValInt p a * padicValInt p b) *
        ((jacobiSym (unit p a) p ^ 2) ^ padicValInt p b *
          (jacobiSym (unit p b) p ^ 2) ^ padicValInt p a) := by ring
    _ = 1 := by rw [h1, h2, h3, one_pow, one_pow, one_pow, mul_one, mul_one]

/-- Two units have symbol 1. -/
theorem oddSym_units {p : ℕ} (hp : p.Prime) {a b : ℤ} (ha : ¬ (p : ℤ) ∣ a) (hb : ¬ (p : ℤ) ∣ b) :
    oddSym p a b = 1 := by
  unfold oddSym
  rw [(val_unit hp ha).1, (val_unit hp hb).1]
  simp

/-- A unit that is a square modulo p has symbol 1 with every integer. -/
theorem oddSym_square {p : ℕ} (hp : p.Prime) {a : ℤ} (ha : ¬ (p : ℤ) ∣ a)
    (hJ : jacobiSym a p = 1) (b : ℤ) : oddSym p a b = 1 := by
  unfold oddSym
  rw [(val_unit hp ha).1, (val_unit hp ha).2, hJ]
  simp

theorem oddSym_prime_left {p : ℕ} (hp : p.Prime) {b : ℤ} (hb : ¬ (p : ℤ) ∣ b) :
    oddSym p p b = jacobiSym b p := by
  unfold oddSym
  rw [(val_self hp).1, (val_self hp).2, (val_unit hp hb).1, (val_unit hp hb).2]
  simp

theorem oddSym_prime_self {p : ℕ} (hp : p.Prime) : oddSym p p p = jacobiSym (-1) p := by
  unfold oddSym
  rw [(val_self hp).1, (val_self hp).2]
  simp [jacobiSym.one_left]

/-- The valuation of a nonzero square is even and its unit is the square of a unit. -/
theorem sq_decomposed {p : ℕ} (hp : p.Prime) {r w : ℤ} {n : ℕ} (h : r ^ 2 = (p : ℤ) ^ n * w)
    (hw : ¬ (p : ℤ) ∣ w) : n % 2 = 0 ∧ ∃ s : ℤ, w = s ^ 2 ∧ ¬ (p : ℤ) ∣ s := by
  have hr : r ≠ 0 := by
    rintro rfl
    have h0 : (p : ℤ) ^ n * w = 0 := by rw [← h]; ring
    rcases mul_eq_zero.mp h0 with h0 | h0
    · exact pow_ne_zero n (prime_ne_zero hp) h0
    · exact hw (by rw [h0]; exact dvd_zero _)
  have hs := unit_not_dvd hp hr
  have e : r ^ 2 = (p : ℤ) ^ (2 * padicValInt p r) * unit p r ^ 2 := by
    calc r ^ 2 = ((p : ℤ) ^ padicValInt p r * unit p r) ^ 2 := by rw [unit_mul]
      _ = (p : ℤ) ^ (2 * padicValInt p r) * unit p r ^ 2 := by ring
  have hs2 : ¬ (p : ℤ) ∣ unit p r ^ 2 := fun hd =>
    hs ((Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow hd)
  obtain ⟨v1, u1⟩ := decomposed hp e hs2
  obtain ⟨v2, u2⟩ := decomposed hp h hw
  refine ⟨by omega, unit p r, ?_, hs⟩
  rw [← u2, u1]

theorem oddSym_sum_sq_le {p : ℕ} (hp : p.Prime) {a b r : ℤ} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : a + b = r ^ 2) (hle : padicValInt p a ≤ padicValInt p b) : oddSym p a b = 1 := by
  have hua := unit_not_dvd hp ha
  have hub := unit_not_dvd hp hb
  have j1 : jacobiSym (-1) p ^ 2 = 1 := jac_sq hp (not_dvd_neg_one hp)
  have ja := jac_sq hp hua
  have jb := jac_sq hp hub
  have ea := unit_mul p a
  have eb := unit_mul p b
  unfold oddSym
  generalize padicValInt p a = α at *
  generalize padicValInt p b = β at *
  generalize unit p a = u at *
  generalize unit p b = v at *
  rcases hle.lt_or_eq with hlt | heq
  · obtain ⟨d, rfl⟩ : ∃ d, β = α + d + 1 := ⟨β - α - 1, by omega⟩
    have hw : ¬ (p : ℤ) ∣ u + (p : ℤ) * ((p : ℤ) ^ d * v) := fun hd =>
      hua ((dvd_add_left (dvd_mul_right _ _)).mp hd)
    have e : r ^ 2 = (p : ℤ) ^ α * (u + (p : ℤ) * ((p : ℤ) ^ d * v)) := by
      rw [← h, ← ea, ← eb]; ring
    obtain ⟨hα, s, hs, hsp⟩ := sq_decomposed hp e hw
    have ju : jacobiSym u p = 1 := by
      have c : jacobiSym u p = jacobiSym (s ^ 2) p :=
        jac_congr ⟨-((p : ℤ) ^ d * v), by rw [← hs]; ring⟩
      rw [c, jacobiSym.pow_left]
      exact jac_sq hp hsp
    have e1 : jacobiSym (-1) p ^ (α * (α + d + 1)) = 1 :=
      pow_even j1 (by simp [Nat.mul_mod, hα])
    have e2 : jacobiSym v p ^ α = 1 := pow_even jb hα
    rw [e1, e2, ju, one_pow, one_mul, one_mul]
  · subst heq
    rcases Nat.mod_two_eq_zero_or_one α with hα | hα
    · have e1 : jacobiSym (-1) p ^ (α * α) = 1 := pow_even j1 (by simp [Nat.mul_mod, hα])
      rw [e1, pow_even ja hα, pow_even jb hα, one_mul, one_mul]
    · have e : r ^ 2 = (p : ℤ) ^ α * (u + v) := by
        rw [← h, ← ea, ← eb]; ring
      have hd : (p : ℤ) ∣ u + v := by
        by_contra hnd
        obtain ⟨hα', -⟩ := sq_decomposed hp e hnd
        omega
      have ju : jacobiSym u p = jacobiSym (-1) p * jacobiSym v p := by
        rw [← jacobiSym.mul_left]
        exact jac_congr (by rw [show u - -1 * v = u + v by ring]; exact hd)
      have e1 : jacobiSym (-1) p ^ (α * α) = jacobiSym (-1) p :=
        pow_odd j1 (by simp [Nat.mul_mod, hα])
      rw [e1, pow_odd ja hα, pow_odd jb hα, ju]
      linear_combination (jacobiSym v p ^ 2) * j1 + jb

/-- If a + b is a square, the symbol of a and b is 1. -/
theorem oddSym_sum_sq {p : ℕ} (hp : p.Prime) {a b r : ℤ} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : a + b = r ^ 2) : oddSym p a b = 1 := by
  rcases le_total (padicValInt p a) (padicValInt p b) with hle | hle
  · exact oddSym_sum_sq_le hp ha hb h hle
  · rw [oddSym_comm]
    exact oddSym_sum_sq_le hp hb ha (by rw [add_comm]; exact h) hle

/-! The symbol at 2. -/

theorem quarter_comm (u v : ℤ) : quarter u v = quarter v u := by
  unfold quarter
  simp only [and_comm]

theorem quarter_mul {u u' : ℤ} (hu : u % 2 = 1) (hu' : u' % 2 = 1) (v : ℤ) :
    quarter (u * u') v = quarter u v * quarter u' v := by
  have h : (u * u') % 4 = (u % 4) * (u' % 4) % 4 := Int.mul_emod u u' 4
  have h1 : u % 4 = 1 ∨ u % 4 = 3 := by omega
  have h2 : u' % 4 = 1 ∨ u' % 4 = 3 := by omega
  unfold quarter
  by_cases hv : v % 4 = 3
  · rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rw [h, h1, h2] <;> simp [hv]
  · simp [hv]

theorem quarter_sq (u v : ℤ) : quarter u v * quarter u v = 1 := by
  unfold quarter
  split_ifs <;> norm_num

theorem eighth_mul {u v : ℤ} (hu : u % 2 = 1) (hv : v % 2 = 1) :
    eighth (u * v) = eighth u * eighth v := by
  have h : (u * v) % 8 = (u % 8) * (v % 8) % 8 := Int.mul_emod u v 8
  have h1 : u % 8 = 1 ∨ u % 8 = 3 ∨ u % 8 = 5 ∨ u % 8 = 7 := by omega
  have h2 : v % 8 = 1 ∨ v % 8 = 3 ∨ v % 8 = 5 ∨ v % 8 = 7 := by omega
  unfold eighth
  rcases h1 with h1 | h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 | h2 <;>
    rw [h, h1, h2] <;> simp

theorem eighth_sq (u : ℤ) : eighth u * eighth u = 1 := by
  unfold eighth
  split_ifs <;> norm_num

theorem unit_two_odd {a : ℤ} (ha : a ≠ 0) : unit 2 a % 2 = 1 := by
  have h := unit_not_dvd Nat.prime_two ha
  have h' : ¬ (2 : ℤ) ∣ unit 2 a := by exact_mod_cast h
  omega

theorem twoSym_comm (a b : ℤ) : twoSym a b = twoSym b a := by
  unfold twoSym
  rw [quarter_comm, mul_comm (eighth (unit 2 a) ^ padicValInt 2 b)]

theorem twoSym_mul {a a' : ℤ} (ha : a ≠ 0) (ha' : a' ≠ 0) (b : ℤ) :
    twoSym (a * a') b = twoSym a b * twoSym a' b := by
  obtain ⟨hv, hu⟩ := val_mul Nat.prime_two ha ha'
  unfold twoSym
  rw [hv, hu, quarter_mul (unit_two_odd ha) (unit_two_odd ha'),
    eighth_mul (unit_two_odd ha) (unit_two_odd ha')]
  ring

theorem twoSym_sq (a b : ℤ) : twoSym a b * twoSym a b = 1 := by
  have h1 := quarter_sq (unit 2 a) (unit 2 b)
  have h2 : ∀ (u : ℤ) (n : ℕ), eighth u ^ n * eighth u ^ n = 1 := fun u n => by
    rw [← mul_pow, eighth_sq, one_pow]
  unfold twoSym
  calc _ = quarter (unit 2 a) (unit 2 b) * quarter (unit 2 a) (unit 2 b) *
        ((eighth (unit 2 a) ^ padicValInt 2 b * eighth (unit 2 a) ^ padicValInt 2 b) *
          (eighth (unit 2 b) ^ padicValInt 2 a * eighth (unit 2 b) ^ padicValInt 2 a)) := by ring
    _ = 1 := by rw [h1, h2, h2, mul_one, mul_one]

theorem twoSym_units {a b : ℤ} (ha : ¬ ((2 : ℕ) : ℤ) ∣ a) (hb : ¬ ((2 : ℕ) : ℤ) ∣ b) :
    twoSym a b = quarter a b := by
  unfold twoSym
  rw [(val_unit Nat.prime_two ha).1, (val_unit Nat.prime_two ha).2,
    (val_unit Nat.prime_two hb).1, (val_unit Nat.prime_two hb).2]
  simp

theorem twoSym_prime_left {b : ℤ} (hb : ¬ ((2 : ℕ) : ℤ) ∣ b) :
    twoSym ((2 : ℕ) : ℤ) b = eighth b := by
  unfold twoSym
  rw [(val_self Nat.prime_two).1, (val_self Nat.prime_two).2,
    (val_unit Nat.prime_two hb).1, (val_unit Nat.prime_two hb).2]
  simp [quarter]

theorem twoSym_prime_self : twoSym ((2 : ℕ) : ℤ) ((2 : ℕ) : ℤ) = 1 := by
  unfold twoSym
  rw [(val_self Nat.prime_two).1, (val_self Nat.prime_two).2]
  simp [quarter, eighth]

/-- An integer that is 1 modulo 8 has symbol 1 with every integer. -/
theorem twoSym_one {a : ℤ} (ha : a % 8 = 1) (b : ℤ) : twoSym a b = 1 := by
  have h2 : ¬ ((2 : ℕ) : ℤ) ∣ a := by
    intro h
    have h' : (2 : ℤ) ∣ a := by exact_mod_cast h
    omega
  have hq : quarter a (unit 2 b) = 1 := by
    unfold quarter
    exact ite_eq_right (by omega)
  have he : eighth a = 1 := by
    unfold eighth
    exact ite_eq_left (Or.inl ha)
  unfold twoSym
  rw [(val_unit Nat.prime_two h2).1, (val_unit Nat.prime_two h2).2, hq, he]
  simp

/-! The symbol at infinity. -/

theorem realSym_comm (a b : ℤ) : realSym a b = realSym b a := by
  unfold realSym
  simp only [and_comm]

theorem realSym_sq (a b : ℤ) : realSym a b * realSym a b = 1 := by
  unfold realSym
  split_ifs <;> norm_num

theorem realSym_nonneg_left {a : ℤ} (ha : 0 ≤ a) (b : ℤ) : realSym a b = 1 := by
  unfold realSym
  exact ite_eq_right (by omega)

theorem realSym_nonneg_right (a : ℤ) {b : ℤ} (hb : 0 ≤ b) : realSym a b = 1 := by
  unfold realSym
  exact ite_eq_right (by omega)

theorem realSym_neg {a b : ℤ} (ha : a < 0) (hb : b < 0) : realSym a b = -1 := by
  unfold realSym
  exact ite_eq_left ⟨ha, hb⟩

theorem realSym_mul {a a' : ℤ} (ha : a ≠ 0) (ha' : a' ≠ 0) (b : ℤ) :
    realSym (a * a') b = realSym a b * realSym a' b := by
  by_cases hb : b < 0
  · rcases lt_or_gt_of_ne ha with h | h <;> rcases lt_or_gt_of_ne ha' with h' | h'
    · rw [realSym_nonneg_left (mul_pos_of_neg_of_neg h h').le, realSym_neg h hb, realSym_neg h' hb]
      norm_num
    · rw [realSym_neg (mul_neg_of_neg_of_pos h h') hb, realSym_neg h hb,
        realSym_nonneg_left h'.le, mul_one]
    · rw [realSym_neg (mul_neg_of_pos_of_neg h h') hb, realSym_nonneg_left h.le,
        realSym_neg h' hb, one_mul]
    · rw [realSym_nonneg_left (mul_pos h h').le, realSym_nonneg_left h.le,
        realSym_nonneg_left h'.le, one_mul]
  · have hb' : 0 ≤ b := not_lt.mp hb
    rw [realSym_nonneg_right _ hb', realSym_nonneg_right _ hb', realSym_nonneg_right _ hb', one_mul]

theorem realSym_sum_sq {a b r : ℤ} (h : a + b = r ^ 2) : realSym a b = 1 := by
  unfold realSym
  refine ite_eq_right fun ⟨h1, h2⟩ => ?_
  nlinarith [sq_nonneg r]

/-! Pairings: symmetric, multiplicative, with values 1 and -1. -/

structure Pairing (f : ℤ → ℤ → ℤ) : Prop where
  symm : ∀ a b, f a b = f b a
  mul : ∀ {a a'} b, a ≠ 0 → a' ≠ 0 → f (a * a') b = f a b * f a' b
  sq : ∀ {a b}, a ≠ 0 → b ≠ 0 → f a b * f a b = 1

theorem Pairing.one {f : ℤ → ℤ → ℤ} (hf : Pairing f) {b : ℤ} (hb : b ≠ 0) : f 1 b = 1 := by
  have h := hf.mul (a := 1) (a' := 1) b one_ne_zero one_ne_zero
  rw [one_mul] at h
  calc f 1 b = f 1 b * f 1 b := h
    _ = 1 := hf.sq one_ne_zero hb

theorem Pairing.prod {f g : ℤ → ℤ → ℤ} (hf : Pairing f) (hg : Pairing g) :
    Pairing fun a b => f a b * g a b where
  symm := by
    intro a b
    show f a b * g a b = f b a * g b a
    rw [hf.symm a b, hg.symm a b]
  mul := by
    intro a a' b ha ha'
    show f (a * a') b * g (a * a') b = f a b * g a b * (f a' b * g a' b)
    rw [hf.mul b ha ha', hg.mul b ha ha']
    ring
  sq := by
    intro a b ha hb
    show f a b * g a b * (f a b * g a b) = 1
    calc f a b * g a b * (f a b * g a b) = (f a b * f a b) * (g a b * g a b) := by ring
      _ = 1 := by rw [hf.sq ha hb, hg.sq ha hb, mul_one]

theorem Pairing.finprod (S : Finset ℕ) {f : ℕ → ℤ → ℤ → ℤ} (h : ∀ p ∈ S, Pairing (f p)) :
    Pairing fun a b => ∏ p ∈ S, f p a b where
  symm := by
    intro a b
    exact Finset.prod_congr rfl fun p hp => (h p hp).symm a b
  mul := by
    intro a a' b ha ha'
    show ∏ p ∈ S, f p (a * a') b = (∏ p ∈ S, f p a b) * ∏ p ∈ S, f p a' b
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun p hp => (h p hp).mul b ha ha'
  sq := by
    intro a b ha hb
    show (∏ p ∈ S, f p a b) * (∏ p ∈ S, f p a b) = 1
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun p hp => (h p hp).sq ha hb

theorem oddSym_pairing {p : ℕ} (hp : p.Prime) : Pairing (oddSym p) :=
  ⟨oddSym_comm p, fun b ha ha' => oddSym_mul hp ha ha' b, fun ha hb => oddSym_sq hp ha hb⟩

theorem twoSym_pairing : Pairing twoSym :=
  ⟨twoSym_comm, fun b ha ha' => twoSym_mul ha ha' b, fun _ _ => twoSym_sq _ _⟩

theorem realSym_pairing : Pairing realSym :=
  ⟨realSym_comm, fun b ha ha' => realSym_mul ha ha' b, fun _ _ => realSym_sq _ _⟩

/-- A property of -1 and of the primes in P that products keep holds for every nonzero
    integer whose primes are in P. -/
theorem mul_induction (P : ℕ → Prop) (Q : ℤ → Prop) (h1 : Q 1) (hneg : Q (-1))
    (hprime : ∀ p : ℕ, p.Prime → P p → Q p)
    (hmul : ∀ a a' : ℤ, a ≠ 0 → a' ≠ 0 → Q a → Q a' → Q (a * a')) (a : ℤ) (ha : a ≠ 0)
    (hP : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ a → P p) : Q a := by
  have nat : ∀ n : ℕ, n ≠ 0 → (∀ p : ℕ, p.Prime → p ∣ n → P p) → Q (n : ℤ) := by
    intro n
    refine induction_on_primes (motive := fun n => n ≠ 0 → (∀ p : ℕ, p.Prime → p ∣ n → P p) →
      Q (n : ℤ)) ?_ ?_ ?_ n
    · intro h
      exact absurd rfl h
    · intro _ _
      exact_mod_cast h1
    · intro p m hp ih hne hall
      have hm : m ≠ 0 := by
        rintro rfl
        exact hne (mul_zero p)
      have step : Q ((p : ℤ) * (m : ℤ)) :=
        hmul _ _ (prime_ne_zero hp) (by exact_mod_cast hm) (hprime p hp (hall p hp (dvd_mul_right p m)))
          (ih hm fun q hq hqm => hall q hq (dvd_mul_of_dvd_right hqm p))
      exact_mod_cast step
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg a
  · exact nat n (by exact_mod_cast ha) fun p hp hd => hP p hp (Int.natCast_dvd_natCast.mpr hd)
  · have hn : n ≠ 0 := by
      rintro rfl
      exact ha (by simp)
    have step : Q (-1 * (n : ℤ)) :=
      hmul _ _ (by norm_num) (by exact_mod_cast hn) hneg
        (nat n hn fun p hp hd => hP p hp ((dvd_neg).mpr (Int.natCast_dvd_natCast.mpr hd)))
    rw [neg_one_mul] at step
    exact step

/-- -1 or a prime in P. -/
def Gen (P : ℕ → Prop) (g : ℤ) : Prop := g = -1 ∨ ∃ q : ℕ, q.Prime ∧ P q ∧ g = q

theorem Gen.ne_zero {P : ℕ → Prop} {g : ℤ} (h : Gen P g) : g ≠ 0 := by
  rcases h with rfl | ⟨q, hq, -, rfl⟩
  · norm_num
  · exact prime_ne_zero hq

/-- A pairing that is 1 on -1 and the primes in P is 1 on all integers with primes in P. -/
theorem Pairing.trivial {f : ℤ → ℤ → ℤ} (hf : Pairing f) (P : ℕ → Prop)
    (gen : ∀ g g' : ℤ, Gen P g → Gen P g' → f g g' = 1) {a b : ℤ} (ha : a ≠ 0) (hb : b ≠ 0)
    (sa : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ a → P p) (sb : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ b → P p) :
    f a b = 1 := by
  have right : ∀ g : ℤ, Gen P g → f g b = 1 := fun g hg =>
    mul_induction P (fun b => f g b = 1) ((hf.symm g 1).trans (hf.one hg.ne_zero))
      (gen g (-1) hg (Or.inl rfl)) (fun q hq hP => gen g q hg (Or.inr ⟨q, hq, hP, rfl⟩))
      (fun b b' hb hb' (h : f g b = 1) (h' : f g b' = 1) =>
        show f g (b * b') = 1 by
          rw [hf.symm g (b * b'), hf.mul g hb hb', hf.symm b g, hf.symm b' g, h, h', mul_one])
      b hb sb
  exact mul_induction P (fun a => f a b = 1) (hf.one hb) (right (-1) (Or.inl rfl))
    (fun q hq hP => right q (Or.inr ⟨q, hq, hP, rfl⟩))
    (fun a a' ha ha' (h : f a b = 1) (h' : f a' b = 1) =>
      show f (a * a') b = 1 by rw [hf.mul b ha ha', h, h', mul_one])
    a ha sa

/-- For a pairing that is 1 when the sum is a square, a cofactor t with
    a * t = r^2 - b * c^2 has the symbol of a. -/
theorem Pairing.cofactor {f : ℤ → ℤ → ℤ} (hf : Pairing f)
    (ss : ∀ {a b r : ℤ}, a ≠ 0 → b ≠ 0 → a + b = r ^ 2 → f a b = 1)
    {a b t r c : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) (ht : t ≠ 0) (h : a * t = r ^ 2 - b * c ^ 2) :
    f a b = f t b := by
  have hat : a * t ≠ 0 := mul_ne_zero ha ht
  have one : f (a * t) b = 1 := by
    rcases eq_or_ne c 0 with rfl | hc
    · have hr : r ≠ 0 := by
        rintro rfl
        exact hat (by rw [h]; ring)
      have e : a * t = r * r := by rw [h]; ring
      rw [e, hf.mul b hr hr]
      exact hf.sq hr hb
    · have hbc : b * (c * c) ≠ 0 := mul_ne_zero hb (mul_ne_zero hc hc)
      have h1 : f (a * t) (b * (c * c)) = 1 := ss hat hbc (by rw [h]; ring)
      have h2 : f (a * t) (b * (c * c)) = f (a * t) b * (f (a * t) c * f (a * t) c) := by
        rw [hf.symm (a * t) (b * (c * c)), hf.mul (a * t) hb (mul_ne_zero hc hc),
          hf.mul (a * t) hc hc, hf.symm b (a * t), hf.symm c (a * t)]
      rw [h2, hf.sq hat hc, mul_one] at h1
      exact h1
  rw [hf.mul b ha ht] at one
  calc f a b = f a b * (f t b * f t b) := by rw [hf.sq ht hb, mul_one]
    _ = (f a b * f t b) * f t b := by ring
    _ = f t b := by rw [one, one_mul]

/-! The product formula on -1, 2 and the odd primes. -/

section generators
variable {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2)
include hS

theorem gen_neg_neg : realSym (-1) (-1) * twoSym (-1) (-1) * ∏ p ∈ S, oddSym p (-1) (-1) = 1 := by
  have h : ∏ p ∈ S, oddSym p (-1) (-1) = 1 := Finset.prod_eq_one fun p hp =>
    oddSym_units (hS p hp).1 (not_dvd_neg_one (hS p hp).1) (not_dvd_neg_one (hS p hp).1)
  rw [h, twoSym_units (not_dvd_neg_one Nat.prime_two) (not_dvd_neg_one Nat.prime_two)]
  decide

theorem gen_neg_two :
    realSym (-1) ((2 : ℕ) : ℤ) * twoSym (-1) ((2 : ℕ) : ℤ) * ∏ p ∈ S, oddSym p (-1) ((2 : ℕ) : ℤ) = 1 := by
  have h : ∏ p ∈ S, oddSym p (-1) ((2 : ℕ) : ℤ) = 1 := Finset.prod_eq_one fun p hp =>
    oddSym_units (hS p hp).1 (not_dvd_neg_one (hS p hp).1)
      (prime_not_dvd (hS p hp).1 Nat.prime_two (hS p hp).2)
  rw [h, twoSym_comm, twoSym_prime_left (not_dvd_neg_one Nat.prime_two)]
  decide

theorem gen_two_two : realSym ((2 : ℕ) : ℤ) ((2 : ℕ) : ℤ) * twoSym ((2 : ℕ) : ℤ) ((2 : ℕ) : ℤ) *
    ∏ p ∈ S, oddSym p ((2 : ℕ) : ℤ) ((2 : ℕ) : ℤ) = 1 := by
  have h : ∏ p ∈ S, oddSym p ((2 : ℕ) : ℤ) ((2 : ℕ) : ℤ) = 1 := Finset.prod_eq_one fun p hp =>
    oddSym_units (hS p hp).1 (prime_not_dvd (hS p hp).1 Nat.prime_two (hS p hp).2)
      (prime_not_dvd (hS p hp).1 Nat.prime_two (hS p hp).2)
  rw [h, twoSym_prime_self]
  decide

theorem gen_neg_prime {q : ℕ} (hq : q ∈ S) :
    realSym (-1) (q : ℤ) * twoSym (-1) (q : ℤ) * ∏ p ∈ S, oddSym p (-1) (q : ℤ) = 1 := by
  obtain ⟨hqp, hq2⟩ := hS q hq
  have h : ∏ p ∈ S, oddSym p (-1) (q : ℤ) = oddSym q (-1) (q : ℤ) := Finset.prod_eq_single q
    (fun p hp hpq => oddSym_units (hS p hp).1 (not_dvd_neg_one (hS p hp).1)
      (prime_not_dvd (hS p hp).1 hqp hpq))
    (fun hn => absurd hq hn)
  have hodd : q % 2 = 1 := hqp.eq_two_or_odd.resolve_left hq2
  rw [h, oddSym_comm, oddSym_prime_left hqp (not_dvd_neg_one hqp),
    twoSym_units (not_dvd_neg_one Nat.prime_two) (prime_not_dvd Nat.prime_two hqp (Ne.symm hq2)),
    jacobiSym.at_neg_one (Nat.odd_iff.mpr hodd), ZMod.χ₄_nat_eq_if_mod_four]
  unfold realSym quarter
  split_ifs <;> omega

theorem gen_two_prime {q : ℕ} (hq : q ∈ S) :
    realSym ((2 : ℕ) : ℤ) (q : ℤ) * twoSym ((2 : ℕ) : ℤ) (q : ℤ) *
      ∏ p ∈ S, oddSym p ((2 : ℕ) : ℤ) (q : ℤ) = 1 := by
  obtain ⟨hqp, hq2⟩ := hS q hq
  have h : ∏ p ∈ S, oddSym p ((2 : ℕ) : ℤ) (q : ℤ) = oddSym q ((2 : ℕ) : ℤ) (q : ℤ) :=
    Finset.prod_eq_single q
      (fun p hp hpq => oddSym_units (hS p hp).1 (prime_not_dvd (hS p hp).1 Nat.prime_two (hS p hp).2)
        (prime_not_dvd (hS p hp).1 hqp hpq))
      (fun hn => absurd hq hn)
  have hodd : q % 2 = 1 := hqp.eq_two_or_odd.resolve_left hq2
  rw [h, oddSym_comm, oddSym_prime_left hqp (prime_not_dvd hqp Nat.prime_two hq2),
    twoSym_prime_left (prime_not_dvd Nat.prime_two hqp (Ne.symm hq2)), Nat.cast_ofNat,
    jacobiSym.at_two (Nat.odd_iff.mpr hodd), ZMod.χ₈_nat_eq_if_mod_eight]
  unfold realSym eighth
  split_ifs <;> omega

theorem gen_prime_self {q : ℕ} (hq : q ∈ S) :
    realSym (q : ℤ) (q : ℤ) * twoSym (q : ℤ) (q : ℤ) * ∏ p ∈ S, oddSym p (q : ℤ) (q : ℤ) = 1 := by
  obtain ⟨hqp, hq2⟩ := hS q hq
  have h : ∏ p ∈ S, oddSym p (q : ℤ) (q : ℤ) = oddSym q (q : ℤ) (q : ℤ) := Finset.prod_eq_single q
    (fun p hp hpq => oddSym_units (hS p hp).1 (prime_not_dvd (hS p hp).1 hqp hpq)
      (prime_not_dvd (hS p hp).1 hqp hpq))
    (fun hn => absurd hq hn)
  have hodd : q % 2 = 1 := hqp.eq_two_or_odd.resolve_left hq2
  have h2 := prime_not_dvd Nat.prime_two hqp (Ne.symm hq2)
  rw [h, oddSym_prime_self hqp, twoSym_units h2 h2, jacobiSym.at_neg_one (Nat.odd_iff.mpr hodd),
    ZMod.χ₄_nat_eq_if_mod_four]
  unfold realSym quarter
  split_ifs <;> omega

theorem gen_prime_prime {q q' : ℕ} (hq : q ∈ S) (hq' : q' ∈ S) (hne : q ≠ q') :
    realSym (q : ℤ) (q' : ℤ) * twoSym (q : ℤ) (q' : ℤ) * ∏ p ∈ S, oddSym p (q : ℤ) (q' : ℤ) = 1 := by
  obtain ⟨hqp, hq2⟩ := hS q hq
  obtain ⟨hqp', hq2'⟩ := hS q' hq'
  have h : ∏ p ∈ S, oddSym p (q : ℤ) (q' : ℤ) = oddSym q (q : ℤ) (q' : ℤ) * oddSym q' (q : ℤ) (q' : ℤ) :=
    Finset.prod_eq_mul q q' hne
      (fun p hp hpq => oddSym_units (hS p hp).1 (prime_not_dvd (hS p hp).1 hqp hpq.1)
        (prime_not_dvd (hS p hp).1 hqp' hpq.2))
      (fun hn => absurd hq hn) (fun hn => absurd hq' hn)
  have hodd : q % 2 = 1 := hqp.eq_two_or_odd.resolve_left hq2
  have hodd' : q' % 2 = 1 := hqp'.eq_two_or_odd.resolve_left hq2'
  have hr := jacobiSym.quadratic_reciprocity_if hodd hodd'
  have hs : jacobiSym (q' : ℤ) q ^ 2 = 1 := jac_sq hqp (prime_not_dvd hqp hqp' hne)
  have hi : realSym (q : ℤ) (q' : ℤ) = 1 := realSym_nonneg_left (by omega) _
  rw [h, oddSym_prime_left hqp (prime_not_dvd hqp hqp' hne), oddSym_comm q',
    oddSym_prime_left hqp' (prime_not_dvd hqp' hqp (Ne.symm hne)),
    twoSym_units (prime_not_dvd Nat.prime_two hqp (Ne.symm hq2))
      (prime_not_dvd Nat.prime_two hqp' (Ne.symm hq2')), hi, ← hr]
  by_cases h3 : q % 4 = 3 ∧ q' % 4 = 3
  · have hq4 : quarter (q : ℤ) (q' : ℤ) = -1 := by
      unfold quarter
      exact ite_eq_left (by omega)
    rw [ite_eq_left h3, hq4]
    linear_combination hs
  · have hq4 : quarter (q : ℤ) (q' : ℤ) = 1 := by
      unfold quarter
      exact ite_eq_right (by omega)
    rw [ite_eq_right h3, hq4]
    linear_combination hs

end generators

/-- The product formula, over 2, infinity and a set of odd primes that holds every odd
    prime of a and of b. -/
theorem product_formula (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2) {a b : ℤ} (ha : a ≠ 0)
    (hb : b ≠ 0) (sa : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ a → p = 2 ∨ p ∈ S)
    (sb : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ b → p = 2 ∨ p ∈ S) :
    realSym a b * twoSym a b * ∏ p ∈ S, oddSym p a b = 1 := by
  have hf : Pairing fun a b => realSym a b * twoSym a b * ∏ p ∈ S, oddSym p a b :=
    (realSym_pairing.prod twoSym_pairing).prod
      (Pairing.finprod S fun p hp => oddSym_pairing (hS p hp).1)
  refine hf.trivial (fun p => p = 2 ∨ p ∈ S) ?_ ha hb sa sb
  rintro g g' (rfl | ⟨q, hq, (rfl | hqS), rfl⟩) (rfl | ⟨q', hq', (rfl | hqS'), rfl⟩)
  · exact gen_neg_neg hS
  · exact gen_neg_two hS
  · exact gen_neg_prime hS hqS'
  · exact (hf.symm ((2 : ℕ) : ℤ) (-1)).trans (gen_neg_two hS)
  · exact gen_two_two hS
  · exact gen_two_prime hS hqS'
  · exact (hf.symm (q : ℤ) (-1)).trans (gen_neg_prime hS hqS)
  · exact (hf.symm (q : ℤ) ((2 : ℕ) : ℤ)).trans (gen_two_prime hS hqS)
  · by_cases e : q = q'
    · subst e
      exact gen_prime_self hS hqS
    · exact gen_prime_prime hS hqS hqS' e

/-- If a + b is a square the symbol at 2 is 1: every other symbol is. -/
theorem twoSym_sum_sq {a b r : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) (h : a + b = r ^ 2) : twoSym a b = 1 := by
  have hS : ∀ p ∈ ((a * b).natAbs.primeFactors).erase 2, p.Prime ∧ p ≠ 2 := fun p hp =>
    ⟨(Nat.mem_primeFactors.mp (Finset.mem_of_mem_erase hp)).1, Finset.ne_of_mem_erase hp⟩
  have mem : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ a * b → p = 2 ∨ p ∈ ((a * b).natAbs.primeFactors).erase 2 :=
    fun p hp hd => by
      by_cases h2 : p = 2
      · exact Or.inl h2
      · exact Or.inr (Finset.mem_erase.mpr ⟨h2, Nat.mem_primeFactors.mpr
          ⟨hp, Int.natCast_dvd.mp hd, Int.natAbs_ne_zero.mpr (mul_ne_zero ha hb)⟩⟩)
  have pf := product_formula _ hS ha hb (fun p hp hd => mem p hp (dvd_mul_of_dvd_left hd b))
    (fun p hp hd => mem p hp (dvd_mul_of_dvd_right hd a))
  rw [realSym_sum_sq h, Finset.prod_eq_one fun p hp => oddSym_sum_sq (hS p hp).1 ha hb h,
    one_mul, mul_one] at pf
  exact pf

theorem oddSym_cofactor {p : ℕ} (hp : p.Prime) {a b t r c : ℤ} (ha : a ≠ 0) (hb : b ≠ 0)
    (ht : t ≠ 0) (h : a * t = r ^ 2 - b * c ^ 2) : oddSym p a b = oddSym p t b :=
  (oddSym_pairing hp).cofactor (fun ha hb h => oddSym_sum_sq hp ha hb h) ha hb ht h

theorem twoSym_cofactor {a b t r c : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) (ht : t ≠ 0)
    (h : a * t = r ^ 2 - b * c ^ 2) : twoSym a b = twoSym t b :=
  twoSym_pairing.cofactor (fun ha hb h => twoSym_sum_sq ha hb h) ha hb ht h

/-! One edge: a pair of integers with two linked norm identities. -/

/-- With a * t = r^2 - b * c^2 and r, c without a common prime, b is a square modulo each
    prime of a that does not divide b. -/
theorem norm_residue {p : ℕ} (hp : p.Prime) {a b t r c e g n : ℤ} (h : a * t = r ^ 2 - b * c ^ 2)
    (bz : e * r + g * c = n) (hn : ¬ (p : ℤ) ∣ n) (ha : (p : ℤ) ∣ a) (hb : ¬ (p : ℤ) ∣ b) :
    jacobiSym b p = 1 := by
  have hpz := Nat.prime_iff_prime_int.mp hp
  have hc : ¬ (p : ℤ) ∣ c := by
    intro hc
    have hr2 : (p : ℤ) ∣ r ^ 2 := by
      have e2 : r ^ 2 = a * t + b * c ^ 2 := by rw [h]; ring
      rw [e2]
      exact dvd_add (dvd_mul_of_dvd_left ha t) (dvd_mul_of_dvd_right (dvd_pow hc two_ne_zero) b)
    apply hn
    rw [← bz]
    exact dvd_add (dvd_mul_of_dvd_right (hpz.dvd_of_dvd_pow hr2) e) (dvd_mul_of_dvd_right hc g)
  have hbc : ¬ (p : ℤ) ∣ b * c ^ 2 := fun hd =>
    (hpz.dvd_or_dvd hd).elim hb fun h' => hc (hpz.dvd_of_dvd_pow h')
  have hr : ¬ (p : ℤ) ∣ r := fun hr => hbc (by
    have e2 : b * c ^ 2 = r ^ 2 - a * t := by rw [h]; ring
    rw [e2]
    exact dvd_sub (dvd_pow hr two_ne_zero) (dvd_mul_of_dvd_left ha t))
  have e1 : jacobiSym (b * c ^ 2) p = jacobiSym (r ^ 2) p := jac_congr (by
    have e2 : b * c ^ 2 - r ^ 2 = -(a * t) := by rw [h]; ring
    rw [e2]
    exact (dvd_neg).mpr (dvd_mul_of_dvd_left ha t))
  rw [jacobiSym.mul_left, jacobiSym.pow_left, jac_sq hp hc, mul_one, jacobiSym.pow_left,
    jac_sq hp hr] at e1
  exact e1

/-- Away from the primes of the two Bezout constants and of the cross constant, the
    symbol of a linked pair is 1. -/
theorem oddSym_off {p : ℕ} (hp : p.Prime) {a b ta tb r1 c1 r2 c2 e1 g1 n1 e2 g2 n2 l m n : ℤ}
    (h1 : a * ta = r1 ^ 2 - b * c1 ^ 2) (h2 : b * tb = r2 ^ 2 - a * c2 ^ 2)
    (bz1 : e1 * r1 + g1 * c1 = n1) (bz2 : e2 * r2 + g2 * c2 = n2) (cross : l * a + m * b = n)
    (hn : ¬ (p : ℤ) ∣ n1 * n2 * n) : oddSym p a b = 1 := by
  have hn1 : ¬ (p : ℤ) ∣ n1 := fun h => hn (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h n2) n)
  have hn2 : ¬ (p : ℤ) ∣ n2 := fun h => hn (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h n1) n)
  have hn3 : ¬ (p : ℤ) ∣ n := fun h => hn (dvd_mul_of_dvd_right h _)
  by_cases ha : (p : ℤ) ∣ a
  · have hb : ¬ (p : ℤ) ∣ b := fun hb => hn3 (by
      rw [← cross]
      exact dvd_add (dvd_mul_of_dvd_right ha l) (dvd_mul_of_dvd_right hb m))
    rw [oddSym_comm]
    exact oddSym_square hp hb (norm_residue hp h1 bz1 hn1 ha hb) a
  · by_cases hb : (p : ℤ) ∣ b
    · exact oddSym_square hp ha (norm_residue hp h2 bz2 hn2 hb ha) b
    · exact oddSym_units hp ha hb

/-- The product formula for one edge: the symbols at infinity, at 2 and at a list of odd
    primes that holds every odd prime of the three constants multiply to 1. -/
theorem edge (E : List ℕ) {a b ta tb r1 c1 r2 c2 e1 g1 n1 e2 g2 n2 l m n : ℤ}
    (hE : ∀ p ∈ E, p.Prime) (odd : ∀ p ∈ E, p ≠ 2) (nd : E.Nodup) (ha : a ≠ 0) (hb : b ≠ 0)
    (h1 : a * ta = r1 ^ 2 - b * c1 ^ 2) (h2 : b * tb = r2 ^ 2 - a * c2 ^ 2)
    (bz1 : e1 * r1 + g1 * c1 = n1) (bz2 : e2 * r2 + g2 * c2 = n2) (cross : l * a + m * b = n)
    (cover : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ n1 * n2 * n → p = 2 ∨ p ∈ E) :
    realSym a b * twoSym a b * (E.map fun p => oddSym p a b).prod = 1 := by
  have hS : ∀ p ∈ E.toFinset ∪ ((a * b).natAbs.primeFactors).erase 2, p.Prime ∧ p ≠ 2 := fun p hp => by
    rcases Finset.mem_union.mp hp with h | h
    · exact ⟨hE p (List.mem_toFinset.mp h), odd p (List.mem_toFinset.mp h)⟩
    · exact ⟨(Nat.mem_primeFactors.mp (Finset.mem_of_mem_erase h)).1, Finset.ne_of_mem_erase h⟩
  have mem : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ a * b →
      p = 2 ∨ p ∈ E.toFinset ∪ ((a * b).natAbs.primeFactors).erase 2 := fun p hp hd => by
    by_cases h2 : p = 2
    · exact Or.inl h2
    · exact Or.inr (Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨h2, Nat.mem_primeFactors.mpr
        ⟨hp, Int.natCast_dvd.mp hd, Int.natAbs_ne_zero.mpr (mul_ne_zero ha hb)⟩⟩))
  have pf := product_formula _ hS ha hb (fun p hp hd => mem p hp (dvd_mul_of_dvd_left hd b))
    (fun p hp hd => mem p hp (dvd_mul_of_dvd_right hd a))
  have sub : ∏ p ∈ E.toFinset, oddSym p a b =
      ∏ p ∈ E.toFinset ∪ ((a * b).natAbs.primeFactors).erase 2, oddSym p a b :=
    Finset.prod_subset Finset.subset_union_left fun p hp hnot =>
      oddSym_off (hS p hp).1 h1 h2 bz1 bz2 cross fun hd =>
        (cover p (hS p hp).1 hd).elim (hS p hp).2 fun hm => hnot (List.mem_toFinset.mpr hm)
  rw [← sub, List.prod_toFinset _ nd] at pf
  exact pf

end Adynatos.Hilbert
