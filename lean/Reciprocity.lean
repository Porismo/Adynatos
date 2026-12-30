import CubeSymbol
import SplitNorm

/- Generalized cubic reciprocity obstructions (d ∈ {2, -2, 4, -4}) on Diophantine curves:
   extends `CubeSymbol` / `SplitNorm` to curves `norm u v * T = c * (R^3 - d * S^3)`.
   Quartic reciprocity lives in standalone `QuarticReciprocity.lean` to keep import
   closures minimal (zero dependency on `QuadraticIdentity` or `SumTwoSquares`). -/
namespace Adynatos.Reciprocity

open Adynatos.CubeSymbol

/-- Prime divisor bound: if prime `p` divides `m` and `m ∣ ps.prod ^ k` with every entry of
    `ps` prime, then `p ∈ ps`. -/
theorem bounded {p : ℕ} {m : ℤ} (hp : p.Prime) (dv : (p : ℤ) ∣ m)
    (ps : List ℕ) (k : ℕ) (hprimes : ∀ q ∈ ps, q.Prime)
    (hm : m.natAbs ∣ ps.prod ^ k) : p ∈ ps := by
  have hd' : p ∣ ps.prod := hp.dvd_of_dvd_pow (dvd_trans (Int.natCast_dvd.mp dv) hm)
  clear dv hm k m
  induction ps with
  | nil =>
    simp only [List.prod_nil] at hd'
    exact absurd (Nat.le_of_dvd (by decide) hd') (by have := hp.two_le; omega)
  | cons q qs ih =>
    rw [List.prod_cons] at hd'
    rcases hp.dvd_mul.mp hd' with hq | hqs
    · have hqp : q.Prime := hprimes q List.mem_cons_self
      rw [(Nat.prime_dvd_prime_iff_eq hp hqp).mp hq]
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem q (ih (fun r hr => hprimes r (List.mem_cons_of_mem q hr)) hqs)

/-- Boyer-Moore mod-9 / mod-2 lifting helper for cubic reciprocity congruences. -/
theorem mod9_mod2_lift {u v : ℤ}
    (h9n : (3 : ZMod 9) * (((u ^ 2 - u * v + v ^ 2 : ℤ) : ZMod 9)) ≠ 0)
    (h9v : (3 : ZMod 9) * (v : ZMod 9) = 0)
    (h2v : (v : ZMod 2) ≠ 0) :
    ¬ (3 : ℤ) ∣ norm u v ∧ (3 : ℤ) ∣ v ∧ ¬ (2 : ℤ) ∣ v := by
  refine ⟨?_, ?_, ?_⟩
  · intro h; apply h9n; obtain ⟨k, hk⟩ := h
    unfold CubeSymbol.norm at hk
    have hcast := congrArg (Int.cast : ℤ → ZMod 9) hk; push_cast at hcast
    push_cast; rw [hcast, ← mul_assoc]
    exact mul_eq_zero_of_left (by decide : (3 : ZMod 9) * 3 = 0) _
  · have h9 : (9 : ℤ) ∣ 3 * v :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ 9).mp (by push_cast; exact h9v)
    obtain ⟨k, hk⟩ := h9; exact ⟨k, by omega⟩
  · intro h; apply h2v; simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr h

/-- For `d ∈ {2, -2, 4, -4}`, if `p ∣ R^3 - d * S^3` and `¬ p ∣ S`, then `2` is a cube mod `p`. -/
theorem cube_two_of_dvd {p : ℕ} [Fact p.Prime] {d R S : ℤ}
    (hd : d = 2 ∨ d = -2 ∨ d = 4 ∨ d = -4)
    (hdvd : (p : ℤ) ∣ R ^ 3 - d * S ^ 3) (hS : ¬ (p : ℤ) ∣ S) :
    ∃ t : ZMod p, t ^ 3 = 2 := by
  have hSnz : (S : ZMod p) ≠ 0 := mt (ZMod.intCast_zmod_eq_zero_iff_dvd S p).mp hS
  have h0 : ((R ^ 3 - d * S ^ 3 : ℤ) : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hdvd
  push_cast at h0
  let q : ZMod p := (R : ZMod p) / (S : ZMod p)
  have hq3 : q ^ 3 = (d : ZMod p) := by
    unfold q
    rw [div_pow, div_eq_iff (pow_ne_zero 3 hSnz)]
    exact sub_eq_zero.mp h0
  rcases hd with rfl | rfl | rfl | rfl
  · exact ⟨q, by simpa using hq3⟩
  · exact ⟨-q, by push_cast at hq3; linear_combination -hq3⟩
  · by_cases hq0 : q = 0
    · refine ⟨0, ?_⟩
      rw [hq0, zero_pow (by decide)] at hq3
      have h40 : ((4 : ℤ) : ZMod p) = 0 := hq3.symm
      have hp4 : p ∣ 4 := by exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd 4 p).mp h40
      have hp2 : p ∣ 2 := (Fact.out : p.Prime).dvd_of_dvd_pow (show p ∣ 2 ^ 2 by simpa using hp4)
      have hpeq : p = 2 := Nat.le_antisymm (Nat.le_of_dvd (by decide) hp2) (Fact.out : p.Prime).two_le
      subst hpeq
      have h20 : (2 : ZMod 2) = 0 := ZMod.natCast_self 2
      simp [h20]
    · refine ⟨2 / q, ?_⟩
      rw [div_pow, div_eq_iff (pow_ne_zero 3 hq0)]
      have hq3' : q ^ 3 = 4 := by simpa using hq3
      calc (2 : ZMod p) ^ 3 = 2 * 4 := by norm_num
        _ = 2 * q ^ 3 := by rw [hq3']
  · by_cases hq0 : q = 0
    · refine ⟨0, ?_⟩
      rw [hq0, zero_pow (by decide)] at hq3
      have h40 : ((-4 : ℤ) : ZMod p) = 0 := hq3.symm
      have hp4 : (p : ℤ) ∣ -4 := (ZMod.intCast_zmod_eq_zero_iff_dvd (-4) p).mp h40
      have hp2 : p ∣ 2 := (Fact.out : p.Prime).dvd_of_dvd_pow
        (show p ∣ 2 ^ 2 by exact_mod_cast (dvd_neg.mp hp4))
      have hpeq : p = 2 := Nat.le_antisymm (Nat.le_of_dvd (by decide) hp2) (Fact.out : p.Prime).two_le
      subst hpeq
      have h20 : (2 : ZMod 2) = 0 := ZMod.natCast_self 2
      simp [h20]
    · refine ⟨-2 / q, ?_⟩
      rw [div_pow, div_eq_iff (pow_ne_zero 3 hq0)]
      have hq3' : q ^ 3 = -4 := by simpa using hq3
      calc (-2 : ZMod p) ^ 3 = 2 * (-4) := by norm_num
        _ = 2 * q ^ 3 := by rw [hq3']

/-- Generalized cubic reciprocity witness on a curve:
    if `norm u v * T = c * (R^3 - d * S^3)` with `d ∈ {2, -2, 4, -4}`, `3 ∤ norm u v`,
    `3 ∣ v`, and `2 ∤ v`, then some split prime `p ≡ 1 (mod 3)` where `2` is not a cube
    divides `norm u v` and either `c` or both `R` and `S`. -/
theorem cubic_witness {u v T c R S d : ℤ}
    (hd : d = 2 ∨ d = -2 ∨ d = 4 ∨ d = -4)
    (iden : norm u v * T = c * (R ^ 3 - d * S ^ 3))
    (good : ¬ 3 ∣ norm u v) (three : 3 ∣ v) (odd_v : ¬ 2 ∣ v) :
    ∃ p : ℕ, p.Prime ∧ 3 ∣ p - 1 ∧ (¬ ∃ t : ZMod p, t ^ 3 = 2) ∧
      (p : ℤ) ∣ norm u v ∧ ((p : ℤ) ∣ c ∨ ((p : ℤ) ∣ R ∧ (p : ℤ) ∣ S)) := by
  by_contra hnone
  push Not at hnone
  apply odd_v
  apply parity u v good three
  intro p hp hsplit hdv
  have : Fact p.Prime := ⟨hp⟩
  by_contra hnocube
  have hbad := hnone p hp hsplit (fun t ht => hnocube ⟨t, ht⟩) hdv
  have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hprod : (p : ℤ) ∣ c * (R ^ 3 - d * S ^ 3) := by
    rw [← iden]; exact dvd_mul_of_dvd_left hdv T
  have hdiff : (p : ℤ) ∣ R ^ 3 - d * S ^ 3 := (hpz.dvd_or_dvd hprod).resolve_left hbad.1
  by_cases hS : (p : ℤ) ∣ S
  · have hR3 : (p : ℤ) ∣ R ^ 3 := by
      convert dvd_add hdiff (dvd_mul_of_dvd_right (dvd_pow hS (by decide : 3 ≠ 0)) d) using 1; ring
    exact hbad.2 (hpz.dvd_of_dvd_pow hR3) hS
  · exact hnocube (cube_two_of_dvd hd hdiff hS)

end Adynatos.Reciprocity
