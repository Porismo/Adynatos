import CubeSymbol
import SplitNorm
import QuadraticIdentity
import Mathlib.NumberTheory.SumTwoSquares
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Tactic.FieldSimp

/- Cubic and quartic reciprocity obstructions on Diophantine curves.
   - Cubic reciprocity (d ∈ {2, -2, 4, -4}) extends `CubeSymbol` / `SplitNorm`
     to curves `norm u v * T = c * (R^3 - d * S^3)` with Bezout + prime sweeps.
   - Quartic reciprocity (d ∈ {2, 8}) proves Gauss's elementary criterion for 2:
     if `2` is a fourth power modulo a prime `p ≡ 1 (mod 8)`, then `p = a^2 + b^2`
     with `Odd a` and `8 ∣ b`, yielding norm-descent obstructions for `u^2 + v^2`. -/
namespace Adynatos.Reciprocity

open Adynatos.CubeSymbol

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

/-- Gauss's quartic reciprocity criterion for 2:
    if `p ≡ 1 (mod 8)` is prime and `2` is a fourth power modulo `p`,
    then `p = a^2 + b^2` with `Odd a` and `8 ∣ b`. -/
theorem norm_of_fourth_two {p : ℕ} [hp : Fact p.Prime] (hp8 : p % 8 = 1)
    (h2 : ∃ t : ZMod p, t ^ 4 = 2) :
    ∃ a b : ℤ, a ^ 2 + b ^ 2 = (p : ℤ) ∧ Odd a ∧ 8 ∣ b := by
  obtain ⟨x, y, hxy⟩ := Nat.Prime.sq_add_sq (p := p) (by omega : p % 4 ≠ 3)
  have hxyZ : (x : ℤ) ^ 2 + (y : ℤ) ^ 2 = (p : ℤ) := by exact_mod_cast hxy
  -- Orient `(a, b)` so `a` is odd and `b` is even.
  have orient : ∃ a b : ℤ, a ^ 2 + b ^ 2 = (p : ℤ) ∧ Odd a ∧ 4 ∣ b ∧ 0 < a ∧ 0 < b := by
    have hpar : (x % 2 = 1 ∧ y % 2 = 0) ∨ (x % 2 = 0 ∧ y % 2 = 1) := by
      have : (x ^ 2 + y ^ 2) % 2 = 1 := by rw [hxy]; omega
      have hx2 : x ^ 2 % 2 = x % 2 := by rcases Nat.mod_two_eq_zero_or_one x with h | h <;> simp [sq, Nat.mul_mod, h]
      have hy2 : y ^ 2 % 2 = y % 2 := by rcases Nat.mod_two_eq_zero_or_one y with h | h <;> simp [sq, Nat.mul_mod, h]
      omega
    have pick (u v : ℕ) (heq : u ^ 2 + v ^ 2 = p) (hu : u % 2 = 1) (hv : v % 2 = 0) :
        ∃ a b : ℤ, a ^ 2 + b ^ 2 = (p : ℤ) ∧ Odd a ∧ 4 ∣ b ∧ 0 < a ∧ 0 < b := by
      have hv4 : 4 ∣ v := by
        obtain ⟨k, rfl⟩ : ∃ k, v = 2 * k := Nat.dvd_of_mod_eq_zero hv
        obtain ⟨m, rfl⟩ : ∃ m, u = 2 * m + 1 := ⟨u / 2, by omega⟩
        have : (2 * m + 1) ^ 2 + (2 * k) ^ 2 = 4 * (m * (m + 1)) + 1 + 4 * k ^ 2 := by ring
        have hm2 : 2 ∣ m * (m + 1) := Nat.even_mul_succ_self m |>.two_dvd
        have hk2 : 2 ∣ k := by
          rcases Nat.mod_two_eq_zero_or_one k with hk0 | hk1
          · exact Nat.dvd_of_mod_eq_zero hk0
          · exfalso
            obtain ⟨j, rfl⟩ : ∃ j, k = 2 * j + 1 := ⟨k / 2, by omega⟩
            obtain ⟨r, hr⟩ := hm2
            have h8 : (2 * m + 1) ^ 2 + (2 * (2 * j + 1)) ^ 2 = 8 * (r + 2 * j ^ 2 + 2 * j) + 5 := by
              linear_combination 4 * hr
            omega
        obtain ⟨j, rfl⟩ := hk2; exact ⟨j, by ring⟩
      have hu0 : 0 < u := by omega
      have hv0 : 0 < v := by
        by_contra h0
        have hvz : v = 0 := by omega
        subst hvz; simp at heq
        have := hp.out.not_isSquare (⟨u, by rw [← sq, heq]⟩ : IsSquare p)
        exact this
      refine ⟨u, v, by exact_mod_cast heq, ?_, by exact_mod_cast hv4, by omega, by omega⟩
      exact ⟨(u / 2 : ℕ), by omega⟩
    rcases hpar with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · exact pick x y hxy hx hy
    · exact pick y x (add_comm (x ^ 2) (y ^ 2) ▸ hxy) hy hx
  obtain ⟨a, b, hab, ha_odd, hb4, ha_pos, hb_pos⟩ := orient
  refine ⟨a, b, hab, ha_odd, ?_⟩
  -- Key identity in ZMod p: ((a + b) / b)^2 = 2 * (a / b).
  have hbp : ¬ (p : ℤ) ∣ b := by
    intro h
    have hle : (p : ℤ) ≤ b := Int.le_of_dvd hb_pos h
    have : (p : ℤ) ^ 2 ≤ b ^ 2 := by nlinarith
    have : (p : ℤ) < (p : ℤ) ^ 2 := by have := hp.out.two_le; nlinarith
    nlinarith [sq_pos_of_ne_zero ha_pos.ne']
  have hbz : (b : ZMod p) ≠ 0 := mt (ZMod.intCast_zmod_eq_zero_iff_dvd b p).mp hbp
  have h0 : ((a ^ 2 + b ^ 2 : ℤ) : ZMod p) = 0 := by
    rw [hab]; norm_cast; exact ZMod.natCast_self p
  push_cast at h0
  have hkey : (((a + b : ℤ) : ZMod p) / (b : ZMod p)) ^ 2 = 2 * ((a : ZMod p) / (b : ZMod p)) := by
    field_simp [hbz]
    push_cast
    linear_combination h0
  have hab_sq : ((a : ZMod p) / (b : ZMod p)) ^ 2 = -1 := by
    field_simp [hbz]
    linear_combination h0
  -- Raise `hkey` to the `(p - 1) / 4`-th power.
  have hp_sub : p - 1 = 8 * ((p - 1) / 8) := by omega
  have hq4 : (p - 1) / 4 = 2 * ((p - 1) / 8) := by omega
  have hq2 : p / 2 = 2 * ((p - 1) / 4) := by omega
  have hpow := congrArg (· ^ ((p - 1) / 4)) hkey
  rw [← pow_mul, ← hq2, mul_pow] at hpow
  -- Evaluate `2 ^ ((p - 1) / 4) = 1` from `t ^ 4 = 2`.
  have h2pow : (2 : ZMod p) ^ ((p - 1) / 4) = 1 := by
    obtain ⟨t, ht⟩ := h2
    have ht0 : t ≠ 0 := by
      rintro rfl
      rw [zero_pow (by decide)] at ht
      have hp2 : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using ht.symm)
      have hle2 : p ≤ 2 := Nat.le_of_dvd (by decide) hp2
      have hge2 : 2 ≤ p := hp.out.two_le
      omega
    rw [← ht, ← pow_mul, show 4 * ((p - 1) / 4) = p - 1 by omega]
    exact ZMod.pow_card_sub_one_eq_one ht0
  rw [h2pow, one_mul, hq4, pow_mul, hab_sq] at hpow
  -- Compute LHS = ((a + b) / b) ^ (p / 2) = jacobiSym (a + b) p * jacobiSym b p (in ZMod p).
  have hlhs_leg : (((a + b : ℤ) : ZMod p) / (b : ZMod p)) ^ (p / 2) =
      ((legendreSym p (a + b) * legendreSym p b : ℤ) : ZMod p) := by
    rw [div_pow]
    have h1 := legendreSym.eq_pow p (a + b)
    have h2' := legendreSym.eq_pow p b
    have hbp_sq : ((legendreSym p b : ℤ) : ZMod p) ^ 2 = 1 := by
      rw [h2', ← pow_mul, show p / 2 * 2 = p - 1 by omega]
      exact ZMod.pow_card_sub_one_eq_one hbz
    rw [div_eq_iff (by rw [← h2']; intro hz; rw [hz, zero_pow (by decide)] at hbp_sq; exact zero_ne_one hbp_sq)]
    rw [Int.cast_mul, h1, ← h2']
    calc (((a + b : ℤ) : ZMod p) ^ (p / 2))
        = (((a + b : ℤ) : ZMod p) ^ (p / 2)) * 1 := (mul_one _).symm
      _ = (((a + b : ℤ) : ZMod p) ^ (p / 2)) * (((legendreSym p b : ℤ) : ZMod p) ^ 2) := by rw [hbp_sq]
      _ = (((a + b : ℤ) : ZMod p) ^ (p / 2)) * ((legendreSym p b : ℤ) : ZMod p) *
            ((legendreSym p b : ℤ) : ZMod p) := by ring
  -- Show `jacobiSym b p = 1`.
  have hJb : jacobiSym b p = 1 := by
    obtain ⟨e, m, hm_odd, hbm⟩ := Nat.exists_eq_two_pow_mul_odd (show b.natAbs ≠ 0 by omega)
    have hb_eq : b = (2 : ℤ) ^ e * (m : ℤ) := by
      have : (b.natAbs : ℤ) = b := Int.natAbs_of_nonneg hb_pos.le
      rw [← this, hbm]; push_cast; rfl
    rw [hb_eq, jacobiSym.mul_left, jacobiSym.pow_left]
    have hJ2 : jacobiSym 2 p = 1 := by
      rw [jacobiSym.at_two (Nat.odd_iff.mpr (by omega)), ZMod.χ₈_nat_eq_if_mod_eight]
      simp [hp8, show p % 2 = 1 by omega]
    rw [hJ2, one_pow, one_mul]
    rw [← jacobiSym.quadratic_reciprocity_one_mod_four (by omega : p % 4 = 1) hm_odd]
    have hm_dvd_b : (m : ℤ) ∣ b := ⟨2 ^ e, by rw [hb_eq, mul_comm]⟩
    have hp_mod : (p : ℤ) ≡ a ^ 2 [ZMOD (m : ℤ)] := by
      rw [← hab]
      exact Int.modEq_iff_dvd.mpr ⟨-(2 ^ e * b), by rw [hb_eq]; ring⟩
    rw [jacobiSym.mod_left' hp_mod, jacobiSym.pow_left, jacobiSym.sq_one]
    -- Need `a.Coprime m` (since `gcd(a, b) = 1` as `a^2 + b^2 = p` is prime)
    have hcop_am : IsCoprime a m := by
      rw [Int.isCoprime_iff_nat_coprime]
      by_contra hnc
      obtain ⟨q, hq, hqa, hqm⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnc
      have hqb : (q : ℤ) ∣ b := dvd_trans (Int.natCast_dvd.mpr hqm) hm_dvd_b
      have hq2p : (q : ℤ) ^ 2 ∣ p := by
        rw [← hab]; exact dvd_add (pow_dvd_pow_of_dvd (Int.natCast_dvd.mpr hqa) 2) (pow_dvd_pow_of_dvd hqb 2)
      have hq2p' : q ^ 2 ∣ p := by exact_mod_cast hq2p
      have hq_eq : q = p := (Nat.prime_dvd_prime_iff_eq hq hp.out).mp (dvd_trans (dvd_pow_self q (by decide)) hq2p')
      subst hq_eq
      have := Nat.le_of_dvd hp.out.pos hq2p'
      have := hp.out.two_le; nlinarith
    exact Int.isCoprime_iff_gcd_eq_one.mp hcop_am
  -- Show `jacobiSym (a + b) p = ZMod.χ₈ (a + b)`.
  have hab_pos : 0 < a + b := by omega
  have hab_odd : Odd (a + b).toNat := by
    obtain ⟨k, hk⟩ := ha_odd
    obtain ⟨j, hj⟩ := hb4
    exact ⟨(k + 2 * j).toNat, by omega⟩
  have hJab : jacobiSym (a + b) p = ZMod.χ₈ (a + b).toNat := by
    have heq : (a + b) = ((a + b).toNat : ℤ) := (Int.toNat_of_nonneg hab_pos.le).symm
    conv_lhs => rw [heq]
    rw [← jacobiSym.quadratic_reciprocity_one_mod_four (by omega : p % 4 = 1) hab_odd]
    have hmod : (p : ℤ) ≡ 2 * a ^ 2 [ZMOD ((a + b).toNat : ℤ)] := by
      rw [← heq, ← hab]
      exact Int.modEq_iff_dvd.mpr ⟨a - b, by ring⟩
    rw [jacobiSym.mod_left' hmod, jacobiSym.mul_left, jacobiSym.at_two hab_odd]
    have hcop_a_ab : Int.gcd a (a + b).toNat = 1 := by
      apply Int.isCoprime_iff_gcd_eq_one.mp
      rw [← heq]
      have hcop_ab : IsCoprime a b := by
        rw [Int.isCoprime_iff_nat_coprime]
        by_contra hnc
        obtain ⟨q, hq, hqa, hqb⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnc
        have hq2p : q ^ 2 ∣ p := by
          have : (q : ℤ) ^ 2 ∣ p := by
            rw [← hab]; exact dvd_add (pow_dvd_pow_of_dvd (Int.natCast_dvd.mpr hqa) 2)
              (pow_dvd_pow_of_dvd (Int.natCast_dvd.mpr hqb) 2)
          exact_mod_cast this
        have hq_eq : q = p := (Nat.prime_dvd_prime_iff_eq hq hp.out).mp (dvd_trans (dvd_pow_self q (by decide)) hq2p)
        subst hq_eq; have := Nat.le_of_dvd hp.out.pos hq2p; have := hp.out.two_le; nlinarith
      rw [add_comm a b]
      simpa using hcop_ab.add_mul_left_right 1
    rw [jacobiSym.pow_left, jacobiSym.sq_one hcop_a_ab, mul_one]
  -- Compare signs in ZMod p (since p is odd, 1 ≠ -1 in ZMod p).
  rw [hlhs_leg, jacobiSym.legendreSym.to_jacobiSym, jacobiSym.legendreSym.to_jacobiSym,
      hJb, mul_one, hJab] at hpow
  have hne : (1 : ZMod p) ≠ (-1 : ZMod p) := by
    intro h
    have h20 : (2 : ZMod p) = 0 := by linear_combination h
    have hp2 : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h20)
    have hle2 : p ≤ 2 := Nat.le_of_dvd (by decide) hp2
    have hge2 : 2 ≤ p := hp.out.two_le
    omega
  -- Evaluate `(-1) ^ ((p - 1) / 8)` and `ZMod.χ₈ (a + b).toNat` mod 8.
  obtain ⟨k, hk⟩ := hb4
  by_contra hnot8
  have hk_odd : k % 2 = 1 := by
    rcases Int.emod_two_eq_zero_or_one k with hk0 | hk1
    · exfalso; obtain ⟨j, rfl⟩ := Int.dvd_of_emod_eq_zero hk0
      exact hnot8 ⟨j, by omega⟩
    · exact hk1
  -- Show `(a + b).toNat % 8` flips `χ₈` relative to `(-1) ^ ((p - 1) / 8)`!
  have hflip : (ZMod.χ₈ (a + b).toNat : ZMod p) = -((-1 : ZMod p) ^ ((p - 1) / 8)) := by
    rw [ZMod.χ₈_nat_eq_if_mod_eight]
    have ha_mod8 : a % 8 = 1 ∨ a % 8 = 3 ∨ a % 8 = 5 ∨ a % 8 = 7 := by
      obtain ⟨m, rfl⟩ := ha_odd; omega
    have hkp : (p - 1) / 8 % 2 = (((a % 8) ^ 2 - 1) / 8 % 2).toNat := by
      have h16 : (p : ℤ) % 16 = (a ^ 2) % 16 := by
        rw [← hab, hk]
        have : a ^ 2 + (4 * k) ^ 2 = a ^ 2 + 16 * k ^ 2 := by ring
        omega
      have ha16 : a ^ 2 % 16 = (a % 8) ^ 2 % 16 := by
        have hdiv : a = 8 * (a / 8) + a % 8 := by omega
        have hsq : a ^ 2 = 16 * (4 * (a / 8) ^ 2 + (a / 8) * (a % 8)) + (a % 8) ^ 2 := by
          linear_combination (a + 8 * (a / 8) + a % 8) * hdiv
        omega
      have hkpZ : ((p : ℤ) - 1) / 8 % 2 = ((a % 8) ^ 2 - 1) / 8 % 2 := by omega
      omega
    have hab_mod8 : (a + b).toNat % 8 = ((a % 8 + 4) % 8).toNat := by omega
    have hab_mod2 : (a + b).toNat % 2 = 1 := by omega
    have hpar_pow : ∀ n : ℕ, (-1 : ZMod p) ^ n = if n % 2 = 0 then 1 else -1 := by
      intro n
      rcases Nat.even_or_odd n with ⟨r, rfl⟩ | ⟨r, rfl⟩
      · simp [show r + r = 2 * r by omega, pow_mul]
      · simp [show (2 * r + 1) % 2 = 1 by omega, pow_succ, pow_mul]
    rw [hpar_pow, hkp, hab_mod2, hab_mod8]
    rcases ha_mod8 with h | h | h | h <;> simp [h]
  rw [hflip] at hpow
  rcases Nat.even_or_odd ((p - 1) / 8) with ⟨r, hr⟩ | ⟨r, hr⟩
  · rw [hr, show r + r = 2 * r by omega, pow_mul] at hpow
    simp at hpow
    exact hne hpow.symm
  · rw [hr, pow_succ, pow_mul] at hpow
    simp at hpow
    exact hne hpow

/-- Factor out a prime `p = a^2 + b^2` (`Odd a, 8 ∣ b`) from `u^2 + v^2` preserving `4 ∣ v` and `8 ∣ v`. -/
private lemma divide_sq {u v a b p : ℤ} (pr : Prime p) (dv : p ∣ u ^ 2 + v ^ 2)
    (rep : a ^ 2 + b ^ 2 = p) (ha : Odd a) (hb : 8 ∣ b) :
    ∃ x y : ℤ, u ^ 2 + v ^ 2 = p * (x ^ 2 + y ^ 2) ∧ (Odd u → Odd x) ∧
      (4 ∣ v → 4 ∣ y) ∧ (8 ∣ y → 8 ∣ v) := by
  have side (r s : ℤ) (hr : r ^ 2 + s ^ 2 = p) (hro : Odd r) (hs8 : 8 ∣ s)
      (hy : p ∣ u * s + v * r) :
      ∃ x y : ℤ, u ^ 2 + v ^ 2 = p * (x ^ 2 + y ^ 2) ∧ (Odd u → Odd x) ∧
        (4 ∣ v → 4 ∣ y) ∧ (8 ∣ y → 8 ∣ v) := by
    obtain ⟨y, ey⟩ := hy
    have hx : p ∣ u * r - v * s := by
      apply pr.dvd_of_dvd_pow (n := 2)
      refine ⟨u ^ 2 + v ^ 2 - p * y ^ 2, ?_⟩
      linear_combination -(u * s + v * r + p * y) * ey + (u ^ 2 + v ^ 2) * hr
    obtain ⟨x, ex⟩ := hx
    have inv_v : v = r * y - s * x := by
      apply mul_left_cancel₀ pr.ne_zero
      linear_combination r * ey - s * ex - v * hr
    have inv_u : u = r * x + s * y := by
      apply mul_left_cancel₀ pr.ne_zero
      linear_combination r * ex + s * ey - u * hr
    have hn : u ^ 2 + v ^ 2 = p * (x ^ 2 + y ^ 2) := by
      apply mul_left_cancel₀ pr.ne_zero
      linear_combination (u * r - v * s + p * x) * ex + (u * s + v * r + p * y) * ey - (u ^ 2 + v ^ 2) * hr
    refine ⟨x, y, hn, ?_, ?_, ?_⟩
    · intro hu
      obtain ⟨kr, hkr⟩ := hro
      obtain ⟨ks, hks⟩ := hs8
      obtain ⟨ku, hku⟩ := hu
      rcases Int.even_or_odd x with ⟨kx, hkx⟩ | hxodd
      · exfalso
        have hpar : u = 2 * ((2 * kr + 1) * kx + 4 * ks * y) := by
          rw [inv_u, hkr, hks, hkx]; ring
        omega
      · exact hxodd
    · intro hv4
      obtain ⟨kr, hkr⟩ := hro
      obtain ⟨ks, hks⟩ := hs8
      have hs4 : (4 : ℤ) ∣ s := by rw [hks]; exact ⟨2 * ks, by ring⟩
      have h4py : (4 : ℤ) ∣ p * y := by
        rw [← ey]
        exact dvd_add (dvd_mul_of_dvd_right hs4 u) (dvd_mul_of_dvd_left hv4 r)
      have hp_odd : p % 2 = 1 := by
        have h1 : p = 2 * (2 * kr ^ 2 + 2 * kr + 32 * ks ^ 2) + 1 := by
          rw [← hr, hkr, hks]; ring
        omega
      have hmod0 : (p * y) % 4 = 0 := Int.emod_eq_zero_of_dvd h4py
      rw [Int.mul_emod] at hmod0
      have hp4 : p % 4 = 1 ∨ p % 4 = 3 := by omega
      rcases hp4 with hp4 | hp4 <;> (rw [hp4] at hmod0; exact ⟨y / 4, by omega⟩)
    · intro hy8
      rw [inv_v]
      exact dvd_sub (dvd_mul_of_dvd_right hy8 r) (dvd_mul_of_dvd_left hs8 x)
  have h : p ∣ (u * b + v * a) * (u * b - v * a) := by
    convert dvd_sub (dvd_mul_of_dvd_right dv (b ^ 2)) (dvd_mul_left p (v ^ 2)) using 1
    linear_combination -v ^ 2 * rep
  rcases pr.dvd_or_dvd h with h | h
  · exact side a b rep ha hb h
  · apply side a (-b) (by linear_combination rep) ha (dvd_neg.mpr hb)
    convert dvd_neg.mpr h using 1; ring

/-- Quartic reciprocity norm-descent: if `u` is odd, `4 ∣ v`, and every prime `p ≡ 1 (mod 4)`
    dividing `u^2 + v^2` has `2` a fourth power mod `p`, then `8 ∣ v`. -/
theorem quartic_parity (u v : ℤ) (hu : Odd u) (hv4 : 4 ∣ v)
    (all : ∀ p : ℕ, p.Prime → p % 4 = 1 → (p : ℤ) ∣ u ^ 2 + v ^ 2 → ∃ t : ZMod p, t ^ 4 = 2) :
    8 ∣ v := by
  by_cases zv : v = 0
  · simp [zv]
  have hlt1 : 1 < u ^ 2 + v ^ 2 := by
    have : 16 ≤ v ^ 2 := by obtain ⟨k, rfl⟩ := hv4; nlinarith [sq_pos_of_ne_zero (show k ≠ 0 by omega)]
    nlinarith [sq_nonneg u]
  obtain ⟨p, hp, dp⟩ := Nat.exists_prime_and_dvd (show (u ^ 2 + v ^ 2).natAbs ≠ 1 by omega)
  have dv : (p : ℤ) ∣ u ^ 2 + v ^ 2 := Int.natCast_dvd.mpr dp
  have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hpodd : p ≠ 2 := by
    rintro rfl
    obtain ⟨ku, rfl⟩ := hu
    obtain ⟨kv, rfl⟩ := hv4
    obtain ⟨t, ht⟩ := dv
    have : (2 * ku + 1) ^ 2 + (4 * kv) ^ 2 = 2 * (2 * ku ^ 2 + 2 * ku + 8 * kv ^ 2) + 1 := by ring
    omega
  have : Fact p.Prime := ⟨hp⟩
  have next : ∃ x y k : ℤ, 1 < k ∧ u ^ 2 + v ^ 2 = k * (x ^ 2 + y ^ 2) ∧
      Odd x ∧ 4 ∣ y ∧ (8 ∣ y → 8 ∣ v) := by
    by_cases hmod4 : p % 4 = 1
    · have h2t := all p hp hmod4 dv
      have hp8 : p % 8 = 1 := by
        obtain ⟨t, ht⟩ := h2t
        have hsq2 : IsSquare (2 : ZMod p) := ⟨t ^ 2, by rw [← pow_two, ← pow_mul, ht]⟩
        have h8 := (ZMod.exists_sq_eq_two_iff hpodd).mp hsq2
        omega
      obtain ⟨a, b, hrep, ha, hb⟩ := norm_of_fourth_two hp8 h2t
      obtain ⟨x, y, hn, hx, hy4, hy8⟩ := divide_sq hpz dv hrep ha hb
      exact ⟨x, y, p, by exact_mod_cast hp.one_lt, hn, hx hu, hy4 hv4, hy8⟩
    · -- Inert prime `p ≡ 3 (mod 4)` divides both `u` and `v`.
      have hp_odd2 : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hpodd
      have hp3 : p % 4 = 3 := by omega
      have hpu : (p : ℤ) ∣ u ∧ (p : ℤ) ∣ v := by
        by_contra hnot
        have hny : ¬ (p : ℤ) ∣ v := by
          intro hpy
          have hpu2 : (p : ℤ) ∣ u ^ 2 := by
            convert dvd_sub dv (dvd_pow hpy (by decide : 2 ≠ 0)) using 1; ring
          exact hnot ⟨hpz.dvd_of_dvd_pow hpu2, hpy⟩
        have hzy : (v : ZMod p) ≠ 0 := mt (ZMod.intCast_zmod_eq_zero_iff_dvd v p).mp hny
        have h0 : ((u ^ 2 + v ^ 2 : ℤ) : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr dv
        push_cast at h0
        have hsq : IsSquare (-1 : ZMod p) := ⟨(u : ZMod p) / (v : ZMod p), by field_simp [hzy]; linear_combination -h0⟩
        exact ((ZMod.exists_sq_eq_neg_one_iff (p := p)).not.mpr (by omega)) hsq
      obtain ⟨x, ex⟩ := hpu.1
      obtain ⟨y, ey⟩ := hpu.2
      refine ⟨x, y, (p : ℤ) ^ 2, by have := hp.two_le; nlinarith, by rw [ex, ey]; ring, ?_, ?_, ?_⟩
      · obtain ⟨ku, hku⟩ := hu
        rcases Int.even_or_odd x with ⟨kx, hkx⟩ | hxodd
        · exfalso
          have hpar : u = 2 * ((p : ℤ) * kx) := by rw [ex, hkx]; ring
          omega
        · exact hxodd
      · rw [ey] at hv4
        have hmod0 : ((p : ℤ) * y) % 4 = 0 := Int.emod_eq_zero_of_dvd hv4
        rw [Int.mul_emod] at hmod0
        have hp4z : (p : ℤ) % 4 = 3 := by exact_mod_cast hp3
        rw [hp4z] at hmod0
        exact ⟨y / 4, by omega⟩
      · rw [ey]; exact fun h => dvd_mul_of_dvd_right h _
  obtain ⟨x, y, k, hk, heq, hx, hy4, hy8⟩ := next
  have hsub : x ^ 2 + y ^ 2 ∣ u ^ 2 + v ^ 2 := ⟨k, by rw [heq, mul_comm]⟩
  have hsmall : x ^ 2 + y ^ 2 < u ^ 2 + v ^ 2 := by
    have hpos : 0 < x ^ 2 + y ^ 2 := by nlinarith [sq_nonneg x, sq_nonneg y]
    nlinarith
  exact hy8 (quartic_parity x y hx hy4 (fun q hq hq4 hqd => all q hq hq4 (dvd_trans hqd hsub)))
termination_by (u ^ 2 + v ^ 2).toNat
decreasing_by omega

/-- Quartic reciprocity witness on a curve:
    if `(u^2 + v^2) * T = c * (R^4 - d * S^4)` with `d ∈ {2, 8}`, `Odd u`, `4 ∣ v`, `8 ∤ v`,
    then some prime `p ≡ 1 (mod 4)` where `2` is not a fourth power divides `u^2 + v^2`
    and either `c` or both `R` and `S`. -/
theorem quartic_witness {u v T c R S d : ℤ} (hd : d = 2 ∨ d = 8)
    (iden : (u ^ 2 + v ^ 2) * T = c * (R ^ 4 - d * S ^ 4))
    (hu : Odd u) (hv4 : 4 ∣ v) (hv8 : ¬ 8 ∣ v) :
    ∃ p : ℕ, p.Prime ∧ p % 4 = 1 ∧ (¬ ∃ t : ZMod p, t ^ 4 = 2) ∧
      (p : ℤ) ∣ u ^ 2 + v ^ 2 ∧ ((p : ℤ) ∣ c ∨ ((p : ℤ) ∣ R ∧ (p : ℤ) ∣ S)) := by
  by_contra hnone
  push Not at hnone
  apply hv8
  apply quartic_parity u v hu hv4
  intro p hp hp4 hdv
  have : Fact p.Prime := ⟨hp⟩
  by_contra hno4
  have hbad := hnone p hp hp4 (fun t ht => hno4 ⟨t, ht⟩) hdv
  have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hprod : (p : ℤ) ∣ c * (R ^ 4 - d * S ^ 4) := by
    rw [← iden]; exact dvd_mul_of_dvd_left hdv T
  have hdiff : (p : ℤ) ∣ R ^ 4 - d * S ^ 4 := (hpz.dvd_or_dvd hprod).resolve_left hbad.1
  by_cases hS : (p : ℤ) ∣ S
  · have hR4 : (p : ℤ) ∣ R ^ 4 := by
      convert dvd_add hdiff (dvd_mul_of_dvd_right (dvd_pow hS (by decide : 4 ≠ 0)) d) using 1; ring
    exact hbad.2 (hpz.dvd_of_dvd_pow hR4) hS
  · have hSnz : (S : ZMod p) ≠ 0 := mt (ZMod.intCast_zmod_eq_zero_iff_dvd S p).mp hS
    have h0 : ((R ^ 4 - d * S ^ 4 : ℤ) : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hdiff
    push_cast at h0
    let q : ZMod p := (R : ZMod p) / (S : ZMod p)
    have hq4 : q ^ 4 = (d : ZMod p) := by
      unfold q; rw [div_pow, div_eq_iff (pow_ne_zero 4 hSnz)]; exact sub_eq_zero.mp h0
    rcases hd with rfl | rfl
    · exact hno4 ⟨q, by simpa using hq4⟩
    · have hq0 : q ≠ 0 := by
        intro hqz
        rw [hqz, zero_pow (by decide)] at hq4
        have hp8 : p ∣ 8 := by exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd 8 p).mp hq4.symm
        have hp2 : p ∣ 2 := hp.dvd_of_dvd_pow (show p ∣ 2 ^ 3 by simpa using hp8)
        have hle2 : p ≤ 2 := Nat.le_of_dvd (by decide) hp2
        have hge2 : 2 ≤ p := hp.two_le
        omega
      have hq4' : q ^ 4 = 8 := by simpa using hq4
      refine hno4 ⟨2 / q, ?_⟩
      rw [div_pow, div_eq_iff (pow_ne_zero 4 hq0)]
      calc (2 : ZMod p) ^ 4 = 2 * 8 := by norm_num
        _ = 2 * q ^ 4 := by rw [hq4']

end Adynatos.Reciprocity
