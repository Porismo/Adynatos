import Mathlib.NumberTheory.PythagoreanTriples
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Int.GCD
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime

/- Certified 2-descent for quartic equations A * (x^4 - y^4) = B * z^4 (x*y*z ≠ 0):
   primitive coprime fourth-power factorization into homogeneous covering spaces,
   closed by Fermat's right-triangle theorem, Sophie Germain factorization,
   Pythagorean 2-descent, or kernel-checked local insolubility. -/
namespace Adynatos.Descent2

private lemma isCoprime_of_pow_left {a b : ℤ} {n : ℕ} (hn : n ≠ 0) (h : IsCoprime (a ^ n) b) :
    IsCoprime a b := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  rw [pow_succ'] at h
  exact h.of_mul_left_left

private lemma isCoprime_of_pow_right {a b : ℤ} {n : ℕ} (hn : n ≠ 0) (h : IsCoprime a (b ^ n)) :
    IsCoprime a b :=
  (isCoprime_of_pow_left hn h.symm).symm

/-- Fermat's right-triangle theorem: no nonzero integers satisfy `a^4 - b^4 = c^2`. -/
theorem not_fermat_4_sub_4_sq : ∀ (a b c : ℤ), a ≠ 0 → b ≠ 0 → c ≠ 0 → a ^ 4 - b ^ 4 ≠ c ^ 2 := by
  intro a
  induction hn : a.natAbs using Nat.strong_induction_on generalizing a with
  | _ n ih =>
    intro b c ha hb hc heq
    by_cases hcop : IsCoprime a b
    · have hmod4 : a % 2 = 1 := by
        rcases Int.emod_two_eq_zero_or_one a with ha2 | ha2
        · rcases Int.emod_two_eq_zero_or_one b with hb2 | hb2
          · exfalso
            have h2 : (2 : ℤ) ∣ Int.gcd a b :=
              Int.dvd_coe_gcd (Int.dvd_of_emod_eq_zero ha2) (Int.dvd_of_emod_eq_zero hb2)
            rw [Int.isCoprime_iff_gcd_eq_one.mp hcop] at h2
            omega
          · exfalso
            have h1 : (a ^ 4 - b ^ 4) % 4 = 3 := by
              obtain ⟨a', rfl⟩ := Int.dvd_of_emod_eq_zero ha2
              obtain ⟨b', rfl⟩ : ∃ k, b = 2 * k + 1 := ⟨b / 2, by omega⟩
              have : (2 * a') ^ 4 - (2 * b' + 1) ^ 4 =
                  4 * (4 * a' ^ 4 - 4 * b' ^ 4 - 8 * b' ^ 3 - 6 * b' ^ 2 - 2 * b' - 1) + 3 := by ring
              omega
            have h2 : c ^ 2 % 4 = 0 ∨ c ^ 2 % 4 = 1 := by
              rcases Int.emod_two_eq_zero_or_one c with hc2 | hc2
              · obtain ⟨c', rfl⟩ := Int.dvd_of_emod_eq_zero hc2
                left; have : (2 * c') ^ 2 = 4 * c' ^ 2 := by ring
                omega
              · obtain ⟨c', rfl⟩ : ∃ k, c = 2 * k + 1 := ⟨c / 2, by omega⟩
                right; have : (2 * c' + 1) ^ 2 = 4 * (c' ^ 2 + c') + 1 := by ring
                omega
            omega
        · exact ha2
      have ha2pos : 0 < a ^ 2 := sq_pos_of_ne_zero ha
      rcases Int.emod_two_eq_zero_or_one b with hb2 | hb2
      · -- Case: b even, c odd
        have hc2 : c % 2 = 1 := by
          obtain ⟨a', rfl⟩ : ∃ k, a = 2 * k + 1 := ⟨a / 2, by omega⟩
          obtain ⟨b', rfl⟩ := Int.dvd_of_emod_eq_zero hb2
          rcases Int.emod_two_eq_zero_or_one c with hc0 | hc1
          · obtain ⟨c', rfl⟩ := Int.dvd_of_emod_eq_zero hc0
            exfalso
            have : (2 * a' + 1) ^ 4 - (2 * b') ^ 4 - (2 * c') ^ 2 =
                2 * (8 * a' ^ 4 + 16 * a' ^ 3 + 12 * a' ^ 2 + 4 * a' - 8 * b' ^ 4 - 2 * c' ^ 2) + 1 := by ring
            omega
          · exact hc1
        have hcop_cb : Int.gcd c (b ^ 2) = 1 := by
          apply Int.isCoprime_iff_gcd_eq_one.mp
          have h1 : IsCoprime (a ^ 4) (b ^ 2) := (hcop.pow_left (m := 4)).pow_right (n := 2)
          have h2 : IsCoprime (c ^ 2) (b ^ 2) := by
            have e : c ^ 2 = a ^ 4 + (-b ^ 2) * b ^ 2 := by linear_combination -heq
            rw [e]; exact h1.add_mul_right_left (-b ^ 2)
          exact (sq c ▸ h2).of_mul_left_left
        have hpt : PythagoreanTriple c (b ^ 2) (a ^ 2) := by
          delta PythagoreanTriple; linear_combination -heq
        obtain ⟨m, n', hm1, hm2, hm3, hm4, hm5, hm6⟩ := hpt.coprime_classification' hcop_cb hc2 ha2pos
        obtain ⟨b', rfl⟩ := Int.dvd_of_emod_eq_zero hb2
        have hmn_eq : m * n' = 2 * b' ^ 2 := by
          have : 2 * (m * n') = 2 * (2 * b' ^ 2) := by linear_combination -hm2
          omega
        have hb'0 : b' ≠ 0 := fun h => hb (by simp [h])
        have hm0 : 0 < m := by
          apply lt_of_le_of_ne hm6
          rintro rfl; simp at hmn_eq; exact hb'0 (by nlinarith)
        have hn0 : 0 < n' := by nlinarith [sq_pos_of_ne_zero hb'0]
        have hsub : ∀ r s : ℤ, 0 < r → 0 < s → Int.gcd r s = 1 →
            a ^ 2 = (2 * r ^ 2) ^ 2 + (s ^ 2) ^ 2 → False := by
          intro r s hr hs hgcd haeq
          have hpt2 : PythagoreanTriple (s ^ 2) (2 * r ^ 2) |a| := by
            delta PythagoreanTriple
            rw [← sq |a|, sq_abs]; linear_combination -haeq
          have hsodd : s ^ 2 % 2 = 1 := by
            rcases Int.emod_two_eq_zero_or_one s with hs0 | hs1
            · obtain ⟨s', rfl⟩ := Int.dvd_of_emod_eq_zero hs0
              have : 2 ∣ a ^ 2 := ⟨2 * r ^ 4 + 8 * s' ^ 4, by linear_combination haeq⟩
              have : a % 2 = 0 := by
                rcases Int.emod_two_eq_zero_or_one a with h0 | h1
                · exact h0
                · obtain ⟨k, rfl⟩ : ∃ k, a = 2 * k + 1 := ⟨a / 2, by omega⟩
                  obtain ⟨t, ht⟩ := this
                  have : (2 * k + 1) ^ 2 = 2 * (2 * k ^ 2 + 2 * k) + 1 := by ring
                  omega
              omega
            · rw [sq, Int.mul_emod, hs1]; decide
          have hgcd2 : Int.gcd (s ^ 2) (2 * r ^ 2) = 1 := by
            apply Int.isCoprime_iff_gcd_eq_one.mp
            have hsr : IsCoprime s r := (Int.isCoprime_iff_gcd_eq_one.mpr hgcd).symm
            have h2s : IsCoprime s 2 := by
              rw [Int.isCoprime_iff_gcd_eq_one]
              have hs1 : s % 2 = 1 := by
                rcases Int.emod_two_eq_zero_or_one s with h0 | h1
                · rw [sq, Int.mul_emod, h0] at hsodd; simp at hsodd
                · exact h1
              have : Int.gcd s 2 = Int.gcd (s % 2) 2 := by rw [Int.gcd_emod]
              rw [this, hs1]; decide
            exact (h2s.pow_left (m := 2)).mul_right (hsr.pow (m := 2) (n := 2))
          obtain ⟨u, v, hu1, hu2, hu3, hu4, _, hu6⟩ :=
            hpt2.coprime_classification' hgcd2 hsodd (abs_pos.mpr ha)
          have huv : u * v = r ^ 2 := by linarith
          have hu0 : 0 < u := by
            apply lt_of_le_of_ne hu6
            rintro rfl; simp at huv; nlinarith
          have hv0 : 0 < v := by nlinarith [sq_pos_of_ne_zero hr.ne']
          obtain ⟨p, hp | hp⟩ := Int.sq_of_gcd_eq_one hu4 huv
          · obtain ⟨q, hq | hq⟩ := Int.sq_of_gcd_eq_one (Int.gcd_comm u v ▸ hu4) (mul_comm u v ▸ huv)
            · have hp0 : p ≠ 0 := by rintro rfl; simp at hp; omega
              have hq0 : q ≠ 0 := by rintro rfl; simp at hq; omega
              have hlt : p.natAbs < n := by
                rw [← hn]
                have h1 : (p.natAbs : ℤ) ≤ p ^ 2 := Int.natAbs_le_self_sq p
                have h2 : u < |a| := by
                  rw [hu3]
                  have : u ≤ u ^ 2 := Int.le_self_sq u
                  have : 0 < v ^ 2 := sq_pos_of_ne_zero hv0.ne'
                  linarith
                have h3 : (p.natAbs : ℤ) < (a.natAbs : ℤ) := by
                  simp only [Int.natCast_natAbs] at h1 ⊢; linarith
                exact_mod_cast h3
              exact ih p.natAbs hlt p rfl q s hp0 hq0 hs.ne'
                (by rw [show p ^ 4 = (p ^ 2) ^ 2 by ring, show q ^ 4 = (q ^ 2) ^ 2 by ring, ← hp, ← hq]; exact hu1.symm)
            · nlinarith [sq_nonneg q]
          · nlinarith [sq_nonneg p]
        rcases Int.emod_two_eq_zero_or_one m with hm_ev | hm_odd
        · obtain ⟨m', rfl⟩ := Int.dvd_of_emod_eq_zero hm_ev
          have hm'n : m' * n' = b' ^ 2 := by linarith
          have hcop' : Int.gcd m' n' = 1 := by
            apply Int.isCoprime_iff_gcd_eq_one.mp
            exact (Int.isCoprime_iff_gcd_eq_one.mpr hm4).of_mul_left_right
          obtain ⟨r, hr | hr⟩ := Int.sq_of_gcd_eq_one hcop' hm'n
          · obtain ⟨s, hs | hs⟩ := Int.sq_of_gcd_eq_one (Int.gcd_comm m' n' ▸ hcop') (mul_comm m' n' ▸ hm'n)
            · have hr0 : r ≠ 0 := by rintro rfl; simp at hr; omega
              have hs0 : s ≠ 0 := by rintro rfl; simp at hs; omega
              have hgcd_rs : Int.gcd |r| |s| = 1 := by
                have h1 : IsCoprime (r ^ 2) (s ^ 2) := by
                  rw [← hr, ← hs]; exact Int.isCoprime_iff_gcd_eq_one.mpr hcop'
                have h2 : IsCoprime r s := isCoprime_of_pow_right (by decide) (isCoprime_of_pow_left (by decide) h1)
                have h3 : Int.gcd r s = 1 := Int.isCoprime_iff_gcd_eq_one.mp h2
                simpa [Int.gcd, Int.natAbs_abs] using h3
              exact hsub |r| |s| (abs_pos.mpr hr0) (abs_pos.mpr hs0) hgcd_rs
                (by rw [sq_abs, sq_abs]; linear_combination hm3 + 4 * (m' + r ^ 2) * hr + (n' + s ^ 2) * hs)
            · nlinarith [sq_nonneg s]
          · nlinarith [sq_nonneg r]
        · have hn_ev : n' % 2 = 0 := by
            rcases Int.emod_two_eq_zero_or_one n' with h0 | h1
            · exact h0
            · exfalso
              obtain ⟨k1, rfl⟩ : ∃ k, m = 2 * k + 1 := ⟨m / 2, by omega⟩
              obtain ⟨k2, rfl⟩ : ∃ k, n' = 2 * k + 1 := ⟨n' / 2, by omega⟩
              have : (2 * k1 + 1) * (2 * k2 + 1) = 2 * (2 * k1 * k2 + k1 + k2) + 1 := by ring
              omega
          obtain ⟨n'', rfl⟩ := Int.dvd_of_emod_eq_zero hn_ev
          have hmn'' : m * n'' = b' ^ 2 := by linarith
          have hcop' : Int.gcd m n'' = 1 := by
            apply Int.isCoprime_iff_gcd_eq_one.mp
            exact (Int.isCoprime_iff_gcd_eq_one.mpr hm4).of_mul_right_right
          obtain ⟨s, hs | hs⟩ := Int.sq_of_gcd_eq_one hcop' hmn''
          · obtain ⟨r, hr | hr⟩ := Int.sq_of_gcd_eq_one (Int.gcd_comm m n'' ▸ hcop') (mul_comm m n'' ▸ hmn'')
            · have hr0 : r ≠ 0 := by rintro rfl; simp at hr; omega
              have hs0 : s ≠ 0 := by rintro rfl; simp at hs; omega
              have hgcd_rs : Int.gcd |r| |s| = 1 := by
                have h1 : IsCoprime (s ^ 2) (r ^ 2) := by
                  rw [← hs, ← hr]; exact Int.isCoprime_iff_gcd_eq_one.mpr hcop'
                have h2 : IsCoprime r s := isCoprime_of_pow_right (by decide) (isCoprime_of_pow_left (by decide) h1.symm)
                have h3 : Int.gcd r s = 1 := Int.isCoprime_iff_gcd_eq_one.mp h2
                simpa [Int.gcd, Int.natAbs_abs] using h3
              exact hsub |r| |s| (abs_pos.mpr hr0) (abs_pos.mpr hs0) hgcd_rs
                (by rw [sq_abs, sq_abs]; linear_combination hm3 + (m + s ^ 2) * hs + 4 * (n'' + r ^ 2) * hr)
            · nlinarith [sq_nonneg r]
          · nlinarith [sq_nonneg s]
      · -- Case: b odd, c even
        have hb2sq : b ^ 2 % 2 = 1 := by rw [sq, Int.mul_emod, hb2]; decide
        have hcop_bc : Int.gcd (b ^ 2) c = 1 := by
          apply Int.isCoprime_iff_gcd_eq_one.mp
          have h1 : IsCoprime (b ^ 2) (a ^ 4) := (hcop.symm.pow_left (m := 2)).pow_right (n := 4)
          have h2 : IsCoprime (b ^ 2) (c ^ 2) := by
            have e : c ^ 2 = a ^ 4 + (-b ^ 2) * b ^ 2 := by linear_combination -heq
            rw [e]; exact h1.add_mul_right_right (-b ^ 2)
          exact isCoprime_of_pow_right (by decide) h2
        have hpt : PythagoreanTriple (b ^ 2) c (a ^ 2) := by
          delta PythagoreanTriple; linear_combination -heq
        obtain ⟨m, n', hm1, hm2, hm3, _, _, _⟩ := hpt.coprime_classification' hcop_bc hb2sq ha2pos
        have hm0 : m ≠ 0 := by rintro rfl; simp at hm2; exact hc hm2
        have hn0 : n' ≠ 0 := by rintro rfl; simp at hm2; exact hc hm2
        have hlt : m.natAbs < n := by
          rw [← hn]
          have h1 : m ^ 2 < a ^ 2 := by nlinarith [sq_pos_of_ne_zero hn0]
          have h2 : (m.natAbs : ℤ) ^ 2 < (a.natAbs : ℤ) ^ 2 := by simpa [sq_abs] using h1
          have h3 : (m.natAbs : ℤ) < (a.natAbs : ℤ) := by nlinarith
          exact_mod_cast h3
        exact ih m.natAbs hlt m rfl n' (a * b) hm0 hn0 (mul_ne_zero ha hb)
          (by linear_combination -(m ^ 2 + n' ^ 2) * hm1 - b ^ 2 * hm3)
    · -- Reduce common prime factor of a and b
      rw [Int.isCoprime_iff_nat_coprime] at hcop
      obtain ⟨p, hp, hpa, hpb⟩ := Nat.Prime.not_coprime_iff_dvd.mp hcop
      obtain ⟨a', rfl⟩ := Int.natCast_dvd.mpr hpa
      obtain ⟨b', rfl⟩ := Int.natCast_dvd.mpr hpb
      have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
      have hpc : (p : ℤ) ^ 2 ∣ c := by
        rw [← Int.pow_dvd_pow_iff two_ne_zero, ← heq]
        exact ⟨a' ^ 4 - b' ^ 4, by ring⟩
      obtain ⟨c', rfl⟩ := hpc
      have ha' : a' ≠ 0 := right_ne_zero_of_mul ha
      have hb' : b' ≠ 0 := right_ne_zero_of_mul hb
      have hc' : c' ≠ 0 := right_ne_zero_of_mul hc
      have hlt : a'.natAbs < n := by
        rw [← hn, Int.natAbs_mul, Int.natAbs_natCast]
        exact lt_mul_of_one_lt_left (Int.natAbs_pos.mpr ha') hp.one_lt
      have heq' : a' ^ 4 - b' ^ 4 = c' ^ 2 := by
        apply mul_left_cancel₀ (pow_ne_zero 4 hp0)
        linear_combination heq
      exact ih a'.natAbs hlt a' rfl b' c' ha' hb' hc' heq'

/-- Direct FLT4 closer for `u^8 + (k * v^4)^2 = w^4` with `u, v, w, k ≠ 0`. -/
theorem close_flt4 {k u v w : ℤ} (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0) (hk : k ≠ 0)
    (heq : u ^ 8 + (k * v ^ 4) ^ 2 = w ^ 4) : False :=
  not_fermat_4_sub_4_sq w (u ^ 2) (k * v ^ 4) hw (pow_ne_zero 2 hu)
    (mul_ne_zero hk (pow_ne_zero 4 hv)) (by linear_combination -heq)

/-- Every positive integer splits as `d * u^4` with `d > 0`, `u > 0`, and `d` fourth-power-free. -/
theorem fourth_power_decomp : ∀ a : ℤ, 0 < a →
    ∃ d u : ℤ, 0 < d ∧ 0 < u ∧ a = d * u ^ 4 ∧ ∀ p : ℕ, p.Prime → ¬ (p : ℤ) ^ 4 ∣ d := by
  intro a
  induction hn : a.toNat using Nat.strong_induction_on generalizing a with
  | _ n ih =>
    intro ha
    by_cases h4 : ∃ p : ℕ, p.Prime ∧ (p : ℤ) ^ 4 ∣ a
    · obtain ⟨p, hp, q, hq⟩ := h4
      have hp0 : (1 : ℤ) < p := by exact_mod_cast hp.one_lt
      have hqpos : 0 < q := by nlinarith [pow_pos (by omega : (0 : ℤ) < p) 4]
      have hlt : q.toNat < n := by
        rw [← hn]
        have hp2 : (1 : ℤ) < (p : ℤ) ^ 2 := by nlinarith
        have hp4 : (1 : ℤ) < (p : ℤ) ^ 4 := by nlinarith
        have : q < a := by nlinarith
        omega
      obtain ⟨d, u, hd, hu, hqd, hfree⟩ := ih q.toNat hlt q rfl hqpos
      refine ⟨d, p * u, hd, by positivity, ?_, hfree⟩
      rw [hq, hqd]; ring
    · push Not at h4
      exact ⟨a, 1, ha, by norm_num, by ring, h4⟩

/-- Reduce `A * (x^4 - y^4) = B * z^4` (`x*y*z ≠ 0`) to a primitive positive-factor solution. -/
theorem strip_gcd {A B : ℤ} (hA : 0 < A) (hB : 0 < B)
    (hBfree : ∀ p : ℕ, p.Prime → ¬ (p : ℤ) ^ 4 ∣ B) :
    ∀ x y z : ℤ, x * y * z ≠ 0 → A * (x ^ 4 - y ^ 4) = B * z ^ 4 →
      ∃ x' y' z' : ℤ, IsCoprime x' y' ∧ x' * y' * z' ≠ 0 ∧ 0 < x' - y' ∧ 0 < x' + y' ∧
        A * (x' ^ 4 - y' ^ 4) = B * z' ^ 4 := by
  intro x y z
  induction hn : x.natAbs + y.natAbs using Nat.strong_induction_on generalizing x y z with
  | _ n ih =>
    intro hnz heq
    by_cases hcop : IsCoprime x y
    · have hz0 : z ≠ 0 := right_ne_zero_of_mul hnz
      have hdiff : 0 < x ^ 4 - y ^ 4 := by
        have : 0 < B * z ^ 4 := mul_pos hB (by positivity)
        nlinarith
      have hsum2 : 0 < x ^ 2 + y ^ 2 := by
        have hx0 : x ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hnz)
        positivity
      have hprod : 0 < (x - y) * (x + y) := by
        have : (x - y) * (x + y) * (x ^ 2 + y ^ 2) = x ^ 4 - y ^ 4 := by ring
        nlinarith
      rcases lt_or_gt_of_ne (left_ne_zero_of_mul hprod.ne') with hneg | hpos
      · have hneg2 : x + y < 0 := by nlinarith
        refine ⟨-x, -y, z, hcop.neg_left.neg_right, ?_, by omega, by omega, by linear_combination heq⟩
        intro h; apply hnz; linear_combination h
      · have hpos2 : 0 < x + y := by nlinarith
        exact ⟨x, y, z, hcop, hnz, hpos, hpos2, heq⟩
    · rw [Int.isCoprime_iff_nat_coprime] at hcop
      obtain ⟨p, hp, hpx, hpy⟩ := Nat.Prime.not_coprime_iff_dvd.mp hcop
      obtain ⟨x', rfl⟩ := Int.natCast_dvd.mpr hpx
      obtain ⟨y', rfl⟩ := Int.natCast_dvd.mpr hpy
      have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
      have hp4 : (p : ℤ) ^ 4 ∣ B * z ^ 4 :=
        ⟨A * (x' ^ 4 - y' ^ 4), by linear_combination -heq⟩
      have hpz : (p : ℤ) ∣ z := by
        by_contra hnd
        have hcop_pz : IsCoprime ((p : ℤ) ^ 4) (z ^ 4) :=
          ((Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd.mpr hnd).pow
        exact hBfree p hp (hcop_pz.dvd_of_dvd_mul_right hp4)
      obtain ⟨z', rfl⟩ := hpz
      have hnz' : x' * y' * z' ≠ 0 := by
        intro h; apply hnz
        have : (p : ℤ) * x' * ((p : ℤ) * y') * ((p : ℤ) * z') = (p : ℤ) ^ 3 * (x' * y' * z') := by ring
        rw [this, h, mul_zero]
      have hx'0 : x' ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hnz')
      have hlt : x'.natAbs + y'.natAbs < n := by
        rw [← hn, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast]
        have hxpos : 0 < x'.natAbs := Int.natAbs_pos.mpr hx'0
        have h1 : x'.natAbs < p * x'.natAbs := lt_mul_of_one_lt_left hxpos hp.one_lt
        have h2 : y'.natAbs ≤ p * y'.natAbs := Nat.le_mul_of_pos_left _ hp.pos
        omega
      have heq' : A * (x' ^ 4 - y' ^ 4) = B * z' ^ 4 := by
        apply mul_left_cancel₀ (pow_ne_zero 4 hp0)
        linear_combination heq
      exact ih (x'.natAbs + y'.natAbs) hlt x' y' z' rfl hnz' heq'

/-- Every odd prime divides at most one of `x - y`, `x + y`, `x^2 + y^2` when `IsCoprime x y`. -/
theorem odd_coprime_triple {x y : ℤ} (hcop : IsCoprime x y) {p : ℕ} (hp : p.Prime) (hodd : p ≠ 2) :
    ¬ ((p : ℤ) ∣ x - y ∧ (p : ℤ) ∣ x + y) ∧
    ¬ ((p : ℤ) ∣ x - y ∧ (p : ℤ) ∣ x ^ 2 + y ^ 2) ∧
    ¬ ((p : ℤ) ∣ x + y ∧ (p : ℤ) ∣ x ^ 2 + y ^ 2) := by
  have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hp2 : ¬ (p : ℤ) ∣ 2 := by
    intro h; have h2 : p ∣ 2 := by exact_mod_cast h
    have := Nat.le_of_dvd (by decide) h2
    have := hp.two_le; omega
  have not_both : ¬ ((p : ℤ) ∣ x ∧ (p : ℤ) ∣ y) := fun ⟨hx, hy⟩ =>
    hpz.not_isUnit (hcop.isUnit_of_dvd' hx hy)
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨h1, h2⟩
    have h2x : (p : ℤ) ∣ 2 * x := by
      convert dvd_add h1 h2 using 1; ring
    have h2y : (p : ℤ) ∣ 2 * y := by
      convert dvd_sub h2 h1 using 1; ring
    exact not_both ⟨(hpz.dvd_or_dvd h2x).resolve_left hp2, (hpz.dvd_or_dvd h2y).resolve_left hp2⟩
  · rintro ⟨h1, h2⟩
    have h2y2 : (p : ℤ) ∣ 2 * y ^ 2 := by
      have : 2 * y ^ 2 = (x ^ 2 + y ^ 2) - (x - y) * (x + y) := by ring
      rw [this]; exact dvd_sub h2 (dvd_mul_of_dvd_left h1 _)
    have hy : (p : ℤ) ∣ y := hpz.dvd_of_dvd_pow ((hpz.dvd_or_dvd h2y2).resolve_left hp2)
    have hx : (p : ℤ) ∣ x := by
      convert dvd_add h1 hy using 1; ring
    exact not_both ⟨hx, hy⟩
  · rintro ⟨h1, h2⟩
    have h2y2 : (p : ℤ) ∣ 2 * y ^ 2 := by
      have : 2 * y ^ 2 = (x ^ 2 + y ^ 2) - (x + y) * (x - y) := by ring
      rw [this]; exact dvd_sub h2 (dvd_mul_of_dvd_left h1 _)
    have hy : (p : ℤ) ∣ y := hpz.dvd_of_dvd_pow ((hpz.dvd_or_dvd h2y2).resolve_left hp2)
    have hx : (p : ℤ) ∣ x := by
      convert dvd_sub h1 hy using 1; ring
    exact not_both ⟨hx, hy⟩

/-- No prime `p ≡ 3 (mod 4)` divides `x^2 + y^2` for coprime `x, y`. -/
theorem not_three_mod_four_dvd_sum_sq {x y : ℤ} (hcop : IsCoprime x y) {p : ℕ}
    (hp : p.Prime) (hp3 : p % 4 = 3) (hdvd : (p : ℤ) ∣ x ^ 2 + y ^ 2) : False := by
  have : Fact p.Prime := ⟨hp⟩
  have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hny : ¬ (p : ℤ) ∣ y := by
    intro hy
    have hx2 : (p : ℤ) ∣ x ^ 2 := by
      convert dvd_sub hdvd (dvd_pow hy (by decide : 2 ≠ 0)) using 1; ring
    exact hpz.not_isUnit (hcop.isUnit_of_dvd' (hpz.dvd_of_dvd_pow hx2) hy)
  have hzy : (y : ZMod p) ≠ 0 := mt (ZMod.intCast_zmod_eq_zero_iff_dvd y p).mp hny
  have h0 : ((x ^ 2 + y ^ 2 : ℤ) : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hdvd
  push_cast at h0
  have hsq : IsSquare (-1 : ZMod p) := by
    refine ⟨(x : ZMod p) / (y : ZMod p), ?_⟩
    field_simp [hzy]
    linear_combination -h0
  have hnot : ¬ IsSquare (-1 : ZMod p) := (ZMod.exists_sq_eq_neg_one_iff (p := p)).not.mpr (by omega)
  exact hnot hsq

/-- If `x * y = K * w^4` with `0 < x, 0 < y, 0 < K, w ≠ 0`, `IsCoprime x y`, and `IsCoprime x K`,
    then `x` is a fourth power of a positive integer. -/
theorem fourth_power_of_coprime_mul {x y K w : ℤ} (hx : 0 < x) (hy : 0 < y) (hK : 0 < K)
    (hw : w ≠ 0) (hxy : IsCoprime x y) (hxK : IsCoprime x K) (heq : x * y = K * w ^ 4) :
    ∃ t : ℤ, 0 < t ∧ x = t ^ 4 := by
  obtain ⟨d, u', hd, hu', hxu, hfree⟩ := fourth_power_decomp x hx
  suffices hd1 : d = 1 by exact ⟨u', hu', by rw [hxu, hd1, one_mul]⟩
  by_contra hne1
  obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd (show d.natAbs ≠ 1 by omega)
  have hqd' : (q : ℤ) ∣ d := Int.natCast_dvd.mpr hqd
  have hqx : (q : ℤ) ∣ x := dvd_trans hqd' ⟨u' ^ 4, hxu⟩
  have hqz : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq
  have hqnK : ¬ (q : ℤ) ∣ K := fun h => hqz.not_isUnit (hxK.isUnit_of_dvd' hqx h)
  have hqny : ¬ (q : ℤ) ∣ y := fun h => hqz.not_isUnit (hxy.isUnit_of_dvd' hqx h)
  have hx_pos : 0 < x.natAbs := Int.natAbs_pos.mpr hx.ne'
  have hy_pos : 0 < y.natAbs := Int.natAbs_pos.mpr hy.ne'
  have hK_pos : 0 < K.natAbs := Int.natAbs_pos.mpr hK.ne'
  have hw_pos : 0 < w.natAbs := Int.natAbs_pos.mpr hw
  have heq_nat : x.natAbs * y.natAbs = K.natAbs * w.natAbs ^ 4 := by
    simpa [Int.natAbs_mul, Int.natAbs_pow] using congrArg Int.natAbs heq
  have hv_eq := congrArg (fun k => k.factorization q) heq_nat
  simp only [Nat.factorization_mul hx_pos.ne' hy_pos.ne',
    Nat.factorization_mul hK_pos.ne' (pow_ne_zero 4 hw_pos.ne'),
    Nat.factorization_pow, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hv_eq
  have hvy : y.natAbs.factorization q = 0 :=
    Nat.factorization_eq_zero_of_not_dvd (mt Int.natCast_dvd.mpr hqny)
  have hvK : K.natAbs.factorization q = 0 :=
    Nat.factorization_eq_zero_of_not_dvd (mt Int.natCast_dvd.mpr hqnK)
  rw [hvy, hvK, add_zero, zero_add] at hv_eq
  have hxu_nat : x.natAbs = d.natAbs * u'.natAbs ^ 4 := by
    simpa [Int.natAbs_mul, Int.natAbs_pow] using congrArg Int.natAbs hxu
  have hvx : x.natAbs.factorization q = d.natAbs.factorization q + 4 * u'.natAbs.factorization q := by
    rw [hxu_nat, Nat.factorization_mul (Int.natAbs_pos.mpr hd.ne').ne'
          (pow_ne_zero 4 (Int.natAbs_pos.mpr hu'.ne').ne'),
        Nat.factorization_pow, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hvd_pos : 0 < d.natAbs.factorization q :=
    hq.factorization_pos_of_dvd (Int.natAbs_pos.mpr hd.ne').ne' hqd
  have hvd_ge4 : 4 ≤ d.natAbs.factorization q := by omega
  have hq4d : q ^ 4 ∣ d.natAbs := dvd_trans (Nat.pow_dvd_pow q hvd_ge4) (Nat.ordProj_dvd d.natAbs q)
  exact hfree q hq (by exact_mod_cast (Int.natCast_dvd.mpr hq4d))

/-- Sophie Germain closer for `u^8 + 4 * v^8 = K * w^4` with `K = p^e` (`p` odd prime, `K ≠ 5`),
    `u ≠ 0, v ≠ 0, w ≠ 0`, `IsCoprime u (2 * v)`. -/
theorem close_sophie_germain {K u v w : ℤ} {p : ℕ} (hp : p.Prime) (_hpodd : p ≠ 2)
    (hK : K ∣ (p : ℤ) ^ 4) (hKpos : 0 < K) (hK5 : K ≠ 5)
    (hcop : IsCoprime u (2 * v)) (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0)
    (heq : u ^ 8 + 4 * v ^ 8 = K * w ^ 4) : False := by
  let f1 := u ^ 4 + 2 * u ^ 2 * v ^ 2 + 2 * v ^ 4
  let f2 := u ^ 4 - 2 * u ^ 2 * v ^ 2 + 2 * v ^ 4
  have hfac : f1 * f2 = K * w ^ 4 := by unfold f1 f2; linear_combination heq
  have hf1_pos : 0 < f1 := by
    unfold f1; nlinarith [sq_pos_of_ne_zero hu, sq_pos_of_ne_zero hv, sq_nonneg (u ^ 2 + v ^ 2)]
  have hf2_pos : 0 < f2 := by
    unfold f2; nlinarith [sq_pos_of_ne_zero hv, sq_nonneg (u ^ 2 - v ^ 2)]
  have hcop_f : IsCoprime f1 f2 := by
    rw [Int.isCoprime_iff_nat_coprime]
    by_contra hnc
    obtain ⟨q, hq, hq1, hq2⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnc
    have q1 : (q : ℤ) ∣ f1 := Int.natCast_dvd.mpr hq1
    have q2 : (q : ℤ) ∣ f2 := Int.natCast_dvd.mpr hq2
    have hqz : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq
    have hq_2 : q ≠ 2 := by
      rintro rfl
      have : (2 : ℤ) ∣ u ^ 4 := by
        have : u ^ 4 = f1 - 2 * (u ^ 2 * v ^ 2 + v ^ 4) := by unfold f1; ring
        rw [this]; exact dvd_sub q1 (dvd_mul_right 2 _)
      have h2u : (2 : ℤ) ∣ u := hqz.dvd_of_dvd_pow this
      exact hqz.not_isUnit (hcop.isUnit_of_dvd' h2u (dvd_mul_right 2 v))
    have hq_not2 : ¬ (q : ℤ) ∣ 2 := by
      intro h; have h2 : q ∣ 2 := by exact_mod_cast h
      have := Nat.le_of_dvd (by decide) h2; have := hq.two_le; omega
    have hsub : (q : ℤ) ∣ 4 * u ^ 2 * v ^ 2 := by
      have : 4 * u ^ 2 * v ^ 2 = f1 - f2 := by unfold f1 f2; ring
      rw [this]; exact dvd_sub q1 q2
    have hq_uv : (q : ℤ) ∣ u ∨ (q : ℤ) ∣ v := by
      have h1 := (hqz.dvd_or_dvd (show (q : ℤ) ∣ 2 * (2 * (u ^ 2 * v ^ 2)) by
        convert hsub using 1; ring)).resolve_left hq_not2
      have h2 := (hqz.dvd_or_dvd h1).resolve_left hq_not2
      rcases hqz.dvd_or_dvd h2 with h | h
      · exact Or.inl (hqz.dvd_of_dvd_pow h)
      · exact Or.inr (hqz.dvd_of_dvd_pow h)
    rcases hq_uv with hqu | hqv
    · have : (q : ℤ) ∣ 2 * v ^ 4 := by
        have : 2 * v ^ 4 = f1 - u ^ 2 * (u ^ 2 + 2 * v ^ 2) := by unfold f1; ring
        rw [this]; exact dvd_sub q1 (dvd_mul_of_dvd_left (dvd_pow hqu (by decide : 2 ≠ 0)) _)
      have hqv : (q : ℤ) ∣ v := hqz.dvd_of_dvd_pow ((hqz.dvd_or_dvd this).resolve_left hq_not2)
      exact hqz.not_isUnit (hcop.isUnit_of_dvd' hqu (dvd_mul_of_dvd_right hqv 2))
    · have : (q : ℤ) ∣ u ^ 4 := by
        have : u ^ 4 = f1 - v ^ 2 * (2 * u ^ 2 + 2 * v ^ 2) := by unfold f1; ring
        rw [this]; exact dvd_sub q1 (dvd_mul_of_dvd_left (dvd_pow hqv (by decide : 2 ≠ 0)) _)
      have hqu : (q : ℤ) ∣ u := hqz.dvd_of_dvd_pow this
      exact hqz.not_isUnit (hcop.isUnit_of_dvd' hqu (dvd_mul_of_dvd_right hqv 2))
  have hpow4 : ∀ a b : ℤ, 0 < a → 0 < b → IsCoprime a b → a * b = K * w ^ 4 →
      (∃ t : ℤ, a = t ^ 4) ∨ (∃ t : ℤ, b = t ^ 4) := by
    intro a b ha hb hab heqab
    have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    have hnotboth : ¬ ((p : ℤ) ∣ a ∧ (p : ℤ) ∣ b) := fun ⟨h1, h2⟩ =>
      hpz.not_isUnit (hab.isUnit_of_dvd' h1 h2)
    by_cases hpa : (p : ℤ) ∣ a
    · have hcop_bK : IsCoprime b K :=
        ((hpz.coprime_iff_not_dvd.mpr (fun hpb => hnotboth ⟨hpa, hpb⟩)).symm.pow_right (n := 4)).of_isCoprime_of_dvd_right hK
      obtain ⟨t, _, ht⟩ := fourth_power_of_coprime_mul hb ha hKpos hw hab.symm hcop_bK (mul_comm a b ▸ heqab)
      exact Or.inr ⟨t, ht⟩
    · have hcop_aK : IsCoprime a K :=
        ((hpz.coprime_iff_not_dvd.mpr hpa).symm.pow_right (n := 4)).of_isCoprime_of_dvd_right hK
      obtain ⟨t, _, ht⟩ := fourth_power_of_coprime_mul ha hb hKpos hw hab hcop_aK heqab
      exact Or.inl ⟨t, ht⟩
  rcases hpow4 f1 f2 hf1_pos hf2_pos hcop_f hfac with ⟨t, ht⟩ | ⟨t, ht⟩
  · have ht0 : t ≠ 0 := by rintro rfl; simp at ht; omega
    have hsum : u ^ 2 + v ^ 2 ≠ 0 := by positivity
    exact not_fermat_4_sub_4_sq t v (u ^ 2 + v ^ 2) ht0 hv hsum (by unfold f1 at ht; linear_combination -ht)
  · have ht0 : t ≠ 0 := by rintro rfl; simp at ht; omega
    by_cases hdiff : u ^ 2 - v ^ 2 = 0
    · have huv : u ^ 2 = v ^ 2 := by omega
      have hf2v : f2 = v ^ 4 := by unfold f2; linear_combination (u ^ 2 - v ^ 2) * huv
      have hf1v : f1 = 5 * v ^ 4 := by unfold f1; linear_combination (u ^ 2 + 3 * v ^ 2) * huv
      have h5 : 5 * v ^ 8 = K * w ^ 4 := by linear_combination hfac - f2 * hf1v - 5 * v ^ 4 * hf2v
      have hv1 : v ^ 2 = 1 := by
        have hcop_uv : IsCoprime u v := hcop.of_mul_right_right
        have hcop_sq : IsCoprime (u ^ 2) (v ^ 2) := hcop_uv.pow
        rw [huv] at hcop_sq
        have hu1 : IsUnit (v ^ 2) := hcop_sq.isUnit_of_dvd' dvd_rfl dvd_rfl
        rcases Int.isUnit_iff.mp hu1 with h | h
        · exact h
        · nlinarith [sq_nonneg v]
      have h5w : 5 = K * w ^ 4 := by
        have : v ^ 8 = 1 := by linear_combination (v ^ 6 + v ^ 4 + v ^ 2 + 1) * hv1
        linear_combination h5 - 5 * this
      have hw4_ge : 1 ≤ w ^ 4 := by
        have : 1 ≤ w ^ 2 := by nlinarith [sq_pos_of_ne_zero hw]
        nlinarith
      have hKw : w ^ 4 = 1 := by
        by_contra hne
        have : 16 ≤ w ^ 4 := by
          have : 2 ≤ |w| := by
            have hw1 : 0 < |w| := abs_pos.mpr hw
            by_contra hlt
            have : |w| = 1 := by omega
            have : w ^ 2 = 1 := by rw [← sq_abs, this]; norm_num
            have : w ^ 4 = 1 := by linear_combination (w ^ 2 + 1) * this
            exact hne this
          have h1 : 4 ≤ w ^ 2 := by nlinarith [sq_abs w]
          nlinarith
        nlinarith
      rw [hKw, mul_one] at h5w
      exact hK5 h5w.symm
    · exact not_fermat_4_sub_4_sq t v (u ^ 2 - v ^ 2) ht0 hv hdiff (by unfold f2 at ht; linear_combination -ht)

/-- Covering-space decomposition of a primitive solution to `A * (x^4 - y^4) = B * z^4`. -/
theorem covering_decomp {A B x y z : ℤ} (_hA : 0 < A) (_hB : 0 < B)
    (hcop : IsCoprime x y) (hnz : x * y * z ≠ 0) (h1 : 0 < x - y) (h2 : 0 < x + y)
    (heq : A * (x ^ 4 - y ^ 4) = B * z ^ 4) :
    ∃ d1 d2 d3 u v w : ℤ,
      0 < d1 ∧ 0 < d2 ∧ 0 < d3 ∧ 0 < u ∧ 0 < v ∧ 0 < w ∧
      x - y = d1 * u ^ 4 ∧ x + y = d2 * v ^ 4 ∧ x ^ 2 + y ^ 2 = d3 * w ^ 4 ∧
      d1 ^ 2 * u ^ 8 + d2 ^ 2 * v ^ 8 = 2 * d3 * w ^ 4 ∧
      A * d1 * d2 * d3 * (u * v * w) ^ 4 = B * z ^ 4 ∧
      (∀ p : ℕ, p.Prime → ¬ (p : ℤ) ^ 4 ∣ d1) ∧
      (∀ p : ℕ, p.Prime → ¬ (p : ℤ) ^ 4 ∣ d2) ∧
      (∀ p : ℕ, p.Prime → ¬ (p : ℤ) ^ 4 ∣ d3) ∧
      (∀ p : ℕ, p.Prime → p ≠ 2 →
        ¬ ((p : ℤ) ∣ d1 * u ^ 4 ∧ (p : ℤ) ∣ d2 * v ^ 4) ∧
        ¬ ((p : ℤ) ∣ d1 * u ^ 4 ∧ (p : ℤ) ∣ d3 * w ^ 4) ∧
        ¬ ((p : ℤ) ∣ d2 * v ^ 4 ∧ (p : ℤ) ∣ d3 * w ^ 4)) ∧
      (∀ p : ℕ, p.Prime → p % 4 = 3 → ¬ (p : ℤ) ∣ d3 * w ^ 4) ∧
      ((d1 % 2 = 1 ∧ d2 % 2 = 1 ∧ d3 % 2 = 1 ∧ u % 2 = 1 ∧ v % 2 = 1 ∧ w % 2 = 1) ∨
       (d3 % 4 = 2 ∧ w % 2 = 1 ∧
         ((d1 % 4 = 2 ∧ u % 2 = 1 ∧ 4 ∣ d2 * v ^ 4) ∨
          (d2 % 4 = 2 ∧ v % 2 = 1 ∧ 4 ∣ d1 * u ^ 4)))) := by
  have hx0 : x ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hnz)
  have h3 : 0 < x ^ 2 + y ^ 2 := by positivity
  obtain ⟨d1, u, hd1, hu, hx1, hf1⟩ := fourth_power_decomp (x - y) h1
  obtain ⟨d2, v, hd2, hv, hx2, hf2⟩ := fourth_power_decomp (x + y) h2
  obtain ⟨d3, w, hd3, hw, hx3, hf3⟩ := fourth_power_decomp (x ^ 2 + y ^ 2) h3
  have hcov : d1 ^ 2 * u ^ 8 + d2 ^ 2 * v ^ 8 = 2 * d3 * w ^ 4 := by
    linear_combination -(x - y + d1 * u ^ 4) * hx1 - (x + y + d2 * v ^ 4) * hx2 + 2 * hx3
  have hprod : A * d1 * d2 * d3 * (u * v * w) ^ 4 = B * z ^ 4 := by
    have hfac : (x - y) * (x + y) * (x ^ 2 + y ^ 2) = x ^ 4 - y ^ 4 := by ring
    calc A * d1 * d2 * d3 * (u * v * w) ^ 4
        = A * ((d1 * u ^ 4) * (d2 * v ^ 4) * (d3 * w ^ 4)) := by ring
      _ = A * ((x - y) * (x + y) * (x ^ 2 + y ^ 2)) := by rw [← hx1, ← hx2, ← hx3]
      _ = A * (x ^ 4 - y ^ 4) := by rw [hfac]
      _ = B * z ^ 4 := heq
  have hodd_cop : ∀ p : ℕ, p.Prime → p ≠ 2 →
      ¬ ((p : ℤ) ∣ d1 * u ^ 4 ∧ (p : ℤ) ∣ d2 * v ^ 4) ∧
      ¬ ((p : ℤ) ∣ d1 * u ^ 4 ∧ (p : ℤ) ∣ d3 * w ^ 4) ∧
      ¬ ((p : ℤ) ∣ d2 * v ^ 4 ∧ (p : ℤ) ∣ d3 * w ^ 4) := by
    intro p hp hodd
    rw [← hx1, ← hx2, ← hx3]
    exact odd_coprime_triple hcop hp hodd
  have h3mod4 : ∀ p : ℕ, p.Prime → p % 4 = 3 → ¬ (p : ℤ) ∣ d3 * w ^ 4 := by
    intro p hp hp3; rw [← hx3]; exact not_three_mod_four_dvd_sum_sq hcop hp hp3
  have hpar : (d1 % 2 = 1 ∧ d2 % 2 = 1 ∧ d3 % 2 = 1 ∧ u % 2 = 1 ∧ v % 2 = 1 ∧ w % 2 = 1) ∨
      (d3 % 4 = 2 ∧ w % 2 = 1 ∧
        ((d1 % 4 = 2 ∧ u % 2 = 1 ∧ 4 ∣ d2 * v ^ 4) ∨
         (d2 % 4 = 2 ∧ v % 2 = 1 ∧ 4 ∣ d1 * u ^ 4))) := by
    have odd_prod : ∀ a b : ℤ, (a * b ^ 4) % 2 = 1 → a % 2 = 1 ∧ b % 2 = 1 := by
      intro a b hab
      rw [Int.mul_emod] at hab
      rcases Int.emod_two_eq_zero_or_one a with ha | ha <;>
      rcases Int.emod_two_eq_zero_or_one b with hb | hb
      · simp [ha] at hab
      · simp [ha] at hab
      · obtain ⟨k, rfl⟩ := Int.dvd_of_emod_eq_zero hb
        have : (2 * k) ^ 4 % 2 = 0 := by
          have : (2 * k) ^ 4 = 2 * (8 * k ^ 4) := by ring
          omega
        simp [this] at hab
      · exact ⟨ha, hb⟩
    have two_mod4 : ∀ a b : ℤ, (a * b ^ 4) % 4 = 2 → a % 4 = 2 ∧ b % 2 = 1 := by
      intro a b hab
      have hb : b % 2 = 1 := by
        rcases Int.emod_two_eq_zero_or_one b with hb0 | hb1
        · exfalso; obtain ⟨k, rfl⟩ := Int.dvd_of_emod_eq_zero hb0
          have : a * (2 * k) ^ 4 = 4 * (4 * a * k ^ 4) := by ring
          omega
        · exact hb1
      obtain ⟨k, rfl⟩ : ∃ k, b = 2 * k + 1 := ⟨b / 2, by omega⟩
      have hb4 : (2 * k + 1) ^ 4 % 4 = 1 := by
        have : (2 * k + 1) ^ 4 = 4 * (4 * k ^ 4 + 8 * k ^ 3 + 6 * k ^ 2 + 2 * k) + 1 := by ring
        omega
      rw [Int.mul_emod, hb4, mul_one, Int.emod_emod] at hab
      exact ⟨hab, hb⟩
    rcases Int.emod_two_eq_zero_or_one x with hx_ev | hx_odd <;>
    rcases Int.emod_two_eq_zero_or_one y with hy_ev | hy_odd
    · exfalso
      have h2 : (2 : ℤ) ∣ Int.gcd x y :=
        Int.dvd_coe_gcd (Int.dvd_of_emod_eq_zero hx_ev) (Int.dvd_of_emod_eq_zero hy_ev)
      rw [Int.isCoprime_iff_gcd_eq_one.mp hcop] at h2; omega
    · left
      have h1o : (d1 * u ^ 4) % 2 = 1 := by rw [← hx1]; omega
      have h2o : (d2 * v ^ 4) % 2 = 1 := by rw [← hx2]; omega
      have h3o : (d3 * w ^ 4) % 2 = 1 := by
        rw [← hx3]
        obtain ⟨kx, rfl⟩ := Int.dvd_of_emod_eq_zero hx_ev
        obtain ⟨ky, rfl⟩ : ∃ k, y = 2 * k + 1 := ⟨y / 2, by omega⟩
        have : (2 * kx) ^ 2 + (2 * ky + 1) ^ 2 = 2 * (2 * kx ^ 2 + 2 * ky ^ 2 + 2 * ky) + 1 := by ring
        omega
      obtain ⟨a1, b1⟩ := odd_prod d1 u h1o
      obtain ⟨a2, b2⟩ := odd_prod d2 v h2o
      obtain ⟨a3, b3⟩ := odd_prod d3 w h3o
      exact ⟨a1, a2, a3, b1, b2, b3⟩
    · left
      have h1o : (d1 * u ^ 4) % 2 = 1 := by rw [← hx1]; omega
      have h2o : (d2 * v ^ 4) % 2 = 1 := by rw [← hx2]; omega
      have h3o : (d3 * w ^ 4) % 2 = 1 := by
        rw [← hx3]
        obtain ⟨kx, rfl⟩ : ∃ k, x = 2 * k + 1 := ⟨x / 2, by omega⟩
        obtain ⟨ky, rfl⟩ := Int.dvd_of_emod_eq_zero hy_ev
        have : (2 * kx + 1) ^ 2 + (2 * ky) ^ 2 = 2 * (2 * kx ^ 2 + 2 * kx + 2 * ky ^ 2) + 1 := by ring
        omega
      obtain ⟨a1, b1⟩ := odd_prod d1 u h1o
      obtain ⟨a2, b2⟩ := odd_prod d2 v h2o
      obtain ⟨a3, b3⟩ := odd_prod d3 w h3o
      exact ⟨a1, a2, a3, b1, b2, b3⟩
    · right
      obtain ⟨kx, rfl⟩ : ∃ k, x = 2 * k + 1 := ⟨x / 2, by omega⟩
      obtain ⟨ky, rfl⟩ : ∃ k, y = 2 * k + 1 := ⟨y / 2, by omega⟩
      have h3m : (d3 * w ^ 4) % 4 = 2 := by
        rw [← hx3]
        have : (2 * kx + 1) ^ 2 + (2 * ky + 1) ^ 2 = 4 * (kx ^ 2 + kx + ky ^ 2 + ky) + 2 := by ring
        omega
      obtain ⟨hd3m, hwm⟩ := two_mod4 d3 w h3m
      refine ⟨hd3m, hwm, ?_⟩
      by_cases hsub : (kx - ky) % 2 = 1
      · left
        have h1m : (d1 * u ^ 4) % 4 = 2 := by rw [← hx1]; omega
        obtain ⟨hd1m, hum⟩ := two_mod4 d1 u h1m
        refine ⟨hd1m, hum, ?_⟩
        rw [← hx2]; exact ⟨(kx + ky + 1) / 2, by omega⟩
      · right
        have h2m : (d2 * v ^ 4) % 4 = 2 := by rw [← hx2]; omega
        obtain ⟨hd2m, hvm⟩ := two_mod4 d2 v h2m
        refine ⟨hd2m, hvm, ?_⟩
        rw [← hx1]; exact ⟨(kx - ky) / 2, by omega⟩
  exact ⟨d1, d2, d3, u, v, w, hd1, hd2, hd3, hu, hv, hw, hx1, hx2, hx3, hcov, hprod,
    hf1, hf2, hf3, hodd_cop, h3mod4, hpar⟩

/-- Odd-prime factorization constraint on `(d1, d2, d3)` from `A * d1 * d2 * d3 * (u*v*w)^4 = B * z^4`. -/
theorem odd_prime_val {A B d1 d2 d3 u v w z : ℤ} {p r : ℕ}
    (hA : 0 < A) (hB : 0 < B) (hd1 : 0 < d1) (hd2 : 0 < d2) (hd3 : 0 < d3)
    (hu : 0 < u) (hv : 0 < v) (hw : 0 < w) (hz : z ≠ 0)
    (hprod : A * d1 * d2 * d3 * (u * v * w) ^ 4 = B * z ^ 4)
    (hf1 : ∀ q : ℕ, q.Prime → ¬ (q : ℤ) ^ 4 ∣ d1)
    (hf2 : ∀ q : ℕ, q.Prime → ¬ (q : ℤ) ^ 4 ∣ d2)
    (hf3 : ∀ q : ℕ, q.Prime → ¬ (q : ℤ) ^ 4 ∣ d3)
    (hcop : ¬ ((p : ℤ) ∣ d1 * u ^ 4 ∧ (p : ℤ) ∣ d2 * v ^ 4) ∧
            ¬ ((p : ℤ) ∣ d1 * u ^ 4 ∧ (p : ℤ) ∣ d3 * w ^ 4) ∧
            ¬ ((p : ℤ) ∣ d2 * v ^ 4 ∧ (p : ℤ) ∣ d3 * w ^ 4))
    (hp : p.Prime) (hr : r < 4)
    (hmod : (A.natAbs.factorization p + r) % 4 = B.natAbs.factorization p % 4) :
    (r = 0 ∧ d1.natAbs.factorization p = 0 ∧ d2.natAbs.factorization p = 0 ∧ d3.natAbs.factorization p = 0) ∨
    (r ≠ 0 ∧ d1.natAbs.factorization p = r ∧ d2.natAbs.factorization p = 0 ∧ d3.natAbs.factorization p = 0) ∨
    (r ≠ 0 ∧ d2.natAbs.factorization p = r ∧ d1.natAbs.factorization p = 0 ∧ d3.natAbs.factorization p = 0) ∨
    (r ≠ 0 ∧ d3.natAbs.factorization p = r ∧ d1.natAbs.factorization p = 0 ∧ d2.natAbs.factorization p = 0) := by
  have hlt4 : ∀ d : ℤ, 0 < d → (∀ q : ℕ, q.Prime → ¬ (q : ℤ) ^ 4 ∣ d) → d.natAbs.factorization p < 4 := by
    intro d hd hf
    by_contra hge
    have h4 : p ^ 4 ∣ d.natAbs := dvd_trans (Nat.pow_dvd_pow p (by omega)) (Nat.ordProj_dvd d.natAbs p)
    exact hf p hp (by exact_mod_cast (Int.natCast_dvd.mpr h4))
  have v1_lt := hlt4 d1 hd1 hf1
  have v2_lt := hlt4 d2 hd2 hf2
  have v3_lt := hlt4 d3 hd3 hf3
  have hdvd_of_pos : ∀ d : ℤ, 0 < d → 0 < d.natAbs.factorization p → (p : ℤ) ∣ d := by
    intro d hd hpos
    have h1 : p ^ 1 ∣ d.natAbs := dvd_trans (Nat.pow_dvd_pow p hpos) (Nat.ordProj_dvd d.natAbs p)
    simpa using Int.natCast_dvd.mpr h1
  have hn12 : ¬ (0 < d1.natAbs.factorization p ∧ 0 < d2.natAbs.factorization p) := fun ⟨h1, h2⟩ =>
    hcop.1 ⟨dvd_mul_of_dvd_left (hdvd_of_pos d1 hd1 h1) _, dvd_mul_of_dvd_left (hdvd_of_pos d2 hd2 h2) _⟩
  have hn13 : ¬ (0 < d1.natAbs.factorization p ∧ 0 < d3.natAbs.factorization p) := fun ⟨h1, h3⟩ =>
    hcop.2.1 ⟨dvd_mul_of_dvd_left (hdvd_of_pos d1 hd1 h1) _, dvd_mul_of_dvd_left (hdvd_of_pos d3 hd3 h3) _⟩
  have hn23 : ¬ (0 < d2.natAbs.factorization p ∧ 0 < d3.natAbs.factorization p) := fun ⟨h2, h3⟩ =>
    hcop.2.2 ⟨dvd_mul_of_dvd_left (hdvd_of_pos d2 hd2 h2) _, dvd_mul_of_dvd_left (hdvd_of_pos d3 hd3 h3) _⟩
  have heq_nat : A.natAbs * d1.natAbs * d2.natAbs * d3.natAbs * (u.natAbs * v.natAbs * w.natAbs) ^ 4 =
      B.natAbs * z.natAbs ^ 4 := by
    simpa [Int.natAbs_mul, Int.natAbs_pow, mul_assoc] using congrArg Int.natAbs hprod
  have hneA : A.natAbs ≠ 0 := (Int.natAbs_pos.mpr hA.ne').ne'
  have hneB : B.natAbs ≠ 0 := (Int.natAbs_pos.mpr hB.ne').ne'
  have hne1 : d1.natAbs ≠ 0 := (Int.natAbs_pos.mpr hd1.ne').ne'
  have hne2 : d2.natAbs ≠ 0 := (Int.natAbs_pos.mpr hd2.ne').ne'
  have hne3 : d3.natAbs ≠ 0 := (Int.natAbs_pos.mpr hd3.ne').ne'
  have hneuvw : (u.natAbs * v.natAbs * w.natAbs) ^ 4 ≠ 0 := by positivity
  have hnez : z.natAbs ^ 4 ≠ 0 := pow_ne_zero 4 (Int.natAbs_pos.mpr hz).ne'
  have hsum := congrArg (fun k => k.factorization p) heq_nat
  rw [Nat.factorization_mul (by positivity) hneuvw,
      Nat.factorization_mul (by positivity) hne3,
      Nat.factorization_mul (by positivity) hne2,
      Nat.factorization_mul hneA hne1,
      Nat.factorization_mul hneB hnez,
      Nat.factorization_pow, Nat.factorization_pow] at hsum
  simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hsum
  set vA := A.natAbs.factorization p
  set vB := B.natAbs.factorization p
  set v1 := d1.natAbs.factorization p
  set v2 := d2.natAbs.factorization p
  set v3 := d3.natAbs.factorization p
  have hsum4 : (vA + v1 + v2 + v3) % 4 = vB % 4 := by omega
  by_cases h1 : v1 = 0 <;> by_cases h2 : v2 = 0 <;> by_cases h3 : v3 = 0
  · left; omega
  · right; right; right; omega
  · right; right; left; omega
  · exfalso; exact hn23 ⟨by omega, by omega⟩
  · right; left; omega
  · exfalso; exact hn13 ⟨by omega, by omega⟩
  · exfalso; exact hn12 ⟨by omega, by omega⟩
  · exfalso; exact hn12 ⟨by omega, by omega⟩

/-- Extract `v_2(d) = 0` from `d % 2 = 1` and `v_2(d) = 1` from `d % 4 = 2`. -/
theorem val_two_of_odd {d : ℤ} (hd : d % 2 = 1) : d.natAbs.factorization 2 = 0 := by
  apply Nat.factorization_eq_zero_of_not_dvd
  intro h; have h2 : (2 : ℤ) ∣ d := Int.natCast_dvd.mpr h; omega

theorem val_two_of_mod4_two {d : ℤ} (hd : 0 < d) (hm : d % 4 = 2) : d.natAbs.factorization 2 = 1 := by
  have h2 : 2 ∣ d.natAbs := by
    have : (2 : ℤ) ∣ d := ⟨d / 2, by omega⟩
    exact Int.natCast_dvd.mp this
  have h4 : ¬ 4 ∣ d.natAbs := by
    intro h; have : (4 : ℤ) ∣ d := Int.natCast_dvd.mpr h; omega
  have hpos : 1 ≤ d.natAbs.factorization 2 :=
    Nat.prime_two.factorization_pos_of_dvd (Int.natAbs_pos.mpr hd.ne').ne' h2
  have hlt : d.natAbs.factorization 2 < 2 := by
    by_contra hge
    exact h4 (dvd_trans (Nat.pow_dvd_pow 2 (by omega : 2 ≤ d.natAbs.factorization 2)) (Nat.ordProj_dvd d.natAbs 2))
  omega

/-- Compute `v_2(d)` from `A * d1 * d2 * d3 * (u*v*w)^4 = B * z^4` in the both-odd branch. -/
theorem val_two_other {A B d1 d2 d3 u v w z : ℤ} {e : ℕ}
    (hA : 0 < A) (hB : 0 < B) (hd1 : 0 < d1) (hd2 : 0 < d2) (hd3 : 0 < d3)
    (hu : 0 < u) (hv : 0 < v) (hw : 0 < w) (hz : z ≠ 0)
    (hprod : A * d1 * d2 * d3 * (u * v * w) ^ 4 = B * z ^ 4)
    (hf : ∀ q : ℕ, q.Prime → ¬ (q : ℤ) ^ 4 ∣ d2)
    (hv1 : d1.natAbs.factorization 2 = 1) (hv3 : d3.natAbs.factorization 2 = 1)
    (he : e < 4) (hmod : (A.natAbs.factorization 2 + 2 + e) % 4 = B.natAbs.factorization 2 % 4) :
    d2.natAbs.factorization 2 = e := by
  have hlt4 : d2.natAbs.factorization 2 < 4 := by
    by_contra hge
    have h4 : 2 ^ 4 ∣ d2.natAbs := dvd_trans (Nat.pow_dvd_pow 2 (by omega)) (Nat.ordProj_dvd d2.natAbs 2)
    exact hf 2 Nat.prime_two (by exact_mod_cast (Int.natCast_dvd.mpr h4))
  have heq_nat : A.natAbs * d1.natAbs * d2.natAbs * d3.natAbs * (u.natAbs * v.natAbs * w.natAbs) ^ 4 =
      B.natAbs * z.natAbs ^ 4 := by
    simpa [Int.natAbs_mul, Int.natAbs_pow, mul_assoc] using congrArg Int.natAbs hprod
  have hneA : A.natAbs ≠ 0 := (Int.natAbs_pos.mpr hA.ne').ne'
  have hneB : B.natAbs ≠ 0 := (Int.natAbs_pos.mpr hB.ne').ne'
  have hne1 : d1.natAbs ≠ 0 := (Int.natAbs_pos.mpr hd1.ne').ne'
  have hne2 : d2.natAbs ≠ 0 := (Int.natAbs_pos.mpr hd2.ne').ne'
  have hne3 : d3.natAbs ≠ 0 := (Int.natAbs_pos.mpr hd3.ne').ne'
  have hneuvw : (u.natAbs * v.natAbs * w.natAbs) ^ 4 ≠ 0 := by positivity
  have hnez : z.natAbs ^ 4 ≠ 0 := pow_ne_zero 4 (Int.natAbs_pos.mpr hz).ne'
  have hsum := congrArg (fun k => k.factorization 2) heq_nat
  rw [Nat.factorization_mul (by positivity) hneuvw,
      Nat.factorization_mul (by positivity) hne3,
      Nat.factorization_mul (by positivity) hne2,
      Nat.factorization_mul hneA hne1,
      Nat.factorization_mul hneB hnez,
      Nat.factorization_pow, Nat.factorization_pow] at hsum
  simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hsum
  omega

/-- Rule out the odd-even branch when `v_2(A) % 4 ≠ v_2(B) % 4`. -/
theorem val_two_odd_even_absurd {A B d1 d2 d3 u v w z : ℤ}
    (hA : 0 < A) (hB : 0 < B) (hd1 : 0 < d1) (hd2 : 0 < d2) (hd3 : 0 < d3)
    (hu : 0 < u) (hv : 0 < v) (hw : 0 < w) (hz : z ≠ 0)
    (hprod : A * d1 * d2 * d3 * (u * v * w) ^ 4 = B * z ^ 4)
    (hv1 : d1.natAbs.factorization 2 = 0) (hv2 : d2.natAbs.factorization 2 = 0)
    (hv3 : d3.natAbs.factorization 2 = 0)
    (hne : A.natAbs.factorization 2 % 4 ≠ B.natAbs.factorization 2 % 4) : False := by
  have heq_nat : A.natAbs * d1.natAbs * d2.natAbs * d3.natAbs * (u.natAbs * v.natAbs * w.natAbs) ^ 4 =
      B.natAbs * z.natAbs ^ 4 := by
    simpa [Int.natAbs_mul, Int.natAbs_pow, mul_assoc] using congrArg Int.natAbs hprod
  have hneA : A.natAbs ≠ 0 := (Int.natAbs_pos.mpr hA.ne').ne'
  have hneB : B.natAbs ≠ 0 := (Int.natAbs_pos.mpr hB.ne').ne'
  have hne1 : d1.natAbs ≠ 0 := (Int.natAbs_pos.mpr hd1.ne').ne'
  have hne2 : d2.natAbs ≠ 0 := (Int.natAbs_pos.mpr hd2.ne').ne'
  have hne3 : d3.natAbs ≠ 0 := (Int.natAbs_pos.mpr hd3.ne').ne'
  have hneuvw : (u.natAbs * v.natAbs * w.natAbs) ^ 4 ≠ 0 := by positivity
  have hnez : z.natAbs ^ 4 ≠ 0 := pow_ne_zero 4 (Int.natAbs_pos.mpr hz).ne'
  have hsum := congrArg (fun k => k.factorization 2) heq_nat
  rw [Nat.factorization_mul (by positivity) hneuvw,
      Nat.factorization_mul (by positivity) hne3,
      Nat.factorization_mul (by positivity) hne2,
      Nat.factorization_mul hneA hne1,
      Nat.factorization_mul hneB hnez,
      Nat.factorization_pow, Nat.factorization_pow] at hsum
  simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hsum
  omega
private def modPow4 (x m : Nat) : Nat :=
  let x2 := x * x % m
  x2 * x2 % m

private def modPow8 (x m : Nat) : Nat :=
  let x4 := modPow4 x m
  x4 * x4 % m

private lemma modPow4_eq (x m : Nat) : modPow4 x m = x ^ 4 % m := by
  unfold modPow4
  have h4 : x ^ 4 = (x * x) * (x * x) := by ring
  rw [h4, ← Nat.mul_mod]

private lemma modPow8_eq (x m : Nat) : modPow8 x m = x ^ 8 % m := by
  unfold modPow8
  rw [modPow4_eq]
  have h8 : x ^ 8 = x ^ 4 * x ^ 4 := by ring
  rw [h8, ← Nat.mul_mod]

/-- Kernel-checked local insolubility for `c1 * u^8 + c2 * v^8 = c3 * w^4` modulo `m`. -/
def localUnsat (c1 c2 c3 m p : Nat) (uOdd vOdd wOdd : Bool) : Bool :=
  let us := ((List.range m).filter (fun x => !uOdd || x % 2 == 1)).map (fun x => modPow8 x m) |>.eraseDups
  let vs := ((List.range m).filter (fun x => !vOdd || x % 2 == 1)).map (fun x => modPow8 x m) |>.eraseDups
  let ws := ((List.range m).filter (fun x => !wOdd || x % 2 == 1)).map (fun x => modPow4 x m) |>.eraseDups
  us.all fun a => vs.all fun b => ws.all fun c =>
    let bad := p != 0 &&
      ((c1 * a % p == 0 && c2 * b % p == 0) ||
       (c1 * a % p == 0 && c3 * c % p == 0) ||
       (c2 * b % p == 0 && c3 * c % p == 0))
    bad || (c1 * a + c2 * b) % m != c3 * c % m

private theorem mem_pow_list {m exp x : Nat} {oddFlag : Bool} {f : Nat → Nat → Nat}
    (hf : ∀ t, f t m = t ^ exp % m)
    (hm : 0 < m) (hodd : oddFlag = true → 2 ∣ m ∧ x % 2 = 1) :
    x ^ exp % m ∈ (((List.range m).filter (fun t => !oddFlag || t % 2 == 1)).map
      (fun t => f t m)).eraseDups := by
  rw [List.mem_eraseDups]
  refine List.mem_map.mpr ⟨x % m, ?_, ?_⟩
  · rw [List.mem_filter, List.mem_range]
    refine ⟨Nat.mod_lt x hm, ?_⟩
    cases oddFlag with
    | false => rfl
    | true =>
      obtain ⟨h2m, hx⟩ := hodd rfl
      have : x % m % 2 = x % 2 := Nat.mod_mod_of_dvd x h2m
      simp [this, hx]
  · rw [hf, ← Nat.pow_mod]

theorem close_local_mod {c1 c2 c3 m p : Nat} {uOdd vOdd wOdd : Bool} {u v w : ℤ}
    (hm : 0 < m)
    (hcheck : localUnsat c1 c2 c3 m p uOdd vOdd wOdd = true)
    (hu : uOdd = true → 2 ∣ m ∧ u % 2 = 1)
    (hv : vOdd = true → 2 ∣ m ∧ v % 2 = 1)
    (hw : wOdd = true → 2 ∣ m ∧ w % 2 = 1)
    (hprim : p = 0 ∨ (p ∣ m ∧
      ¬ ((p : ℤ) ∣ (c1 : ℤ) * u ^ 8 ∧ (p : ℤ) ∣ (c2 : ℤ) * v ^ 8) ∧
      ¬ ((p : ℤ) ∣ (c1 : ℤ) * u ^ 8 ∧ (p : ℤ) ∣ (c3 : ℤ) * w ^ 4) ∧
      ¬ ((p : ℤ) ∣ (c2 : ℤ) * v ^ 8 ∧ (p : ℤ) ∣ (c3 : ℤ) * w ^ 4)))
    (heq : (c1 : ℤ) * u ^ 8 + (c2 : ℤ) * v ^ 8 = (c3 : ℤ) * w ^ 4) : False := by
  have nat_odd : ∀ t : ℤ, t % 2 = 1 → t.natAbs % 2 = 1 := by intro t ht; omega
  have ha := mem_pow_list (exp := 8) (x := u.natAbs) (f := modPow8) (fun t => modPow8_eq t m) hm (fun h => ⟨(hu h).1, nat_odd u (hu h).2⟩)
  have hb := mem_pow_list (exp := 8) (x := v.natAbs) (f := modPow8) (fun t => modPow8_eq t m) hm (fun h => ⟨(hv h).1, nat_odd v (hv h).2⟩)
  have hc := mem_pow_list (exp := 4) (x := w.natAbs) (f := modPow4) (fun t => modPow4_eq t m) hm (fun h => ⟨(hw h).1, nat_odd w (hw h).2⟩)
  unfold localUnsat at hcheck
  have h1 := List.all_eq_true.mp hcheck _ ha
  have h2 := List.all_eq_true.mp h1 _ hb
  have h3 := List.all_eq_true.mp h2 _ hc
  have heq_nat : c1 * u.natAbs ^ 8 + c2 * v.natAbs ^ 8 = c3 * w.natAbs ^ 4 := by
    have h8u : u ^ 8 = (u.natAbs : ℤ) ^ 8 := by rw [show (8 : ℕ) = 2 * 4 by rfl, pow_mul, pow_mul, Int.natAbs_sq]
    have h8v : v ^ 8 = (v.natAbs : ℤ) ^ 8 := by rw [show (8 : ℕ) = 2 * 4 by rfl, pow_mul, pow_mul, Int.natAbs_sq]
    have h4w : w ^ 4 = (w.natAbs : ℤ) ^ 4 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, Int.natAbs_sq]
    rw [h8u, h8v, h4w] at heq
    exact_mod_cast heq
  have hmod_eq : (c1 * (u.natAbs ^ 8 % m) + c2 * (v.natAbs ^ 8 % m)) % m = c3 * (w.natAbs ^ 4 % m) % m := by
    have h := congrArg (· % m) heq_nat
    simpa [Nat.add_mod, Nat.mul_mod] using h
  simp only [Bool.or_eq_true, bne_iff_ne, ne_eq] at h3
  rcases h3 with hbad | hneq
  · simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.or_eq_true, beq_iff_eq] at hbad
    rcases hprim with rfl | ⟨hpm, hp12, hp13, hp23⟩
    · exact hbad.1 rfl
    · have to_dvd : ∀ (c k : Nat) (t : ℤ) (e : Nat), t ^ e = (t.natAbs : ℤ) ^ e →
          c * (t.natAbs ^ e % m) % p = 0 → (p : ℤ) ∣ (c : ℤ) * t ^ e := by
        intro c k t e hte h0
        have hm1 : (c * t.natAbs ^ e) % p = 0 := by
          rw [Nat.mul_mod, ← Nat.mod_mod_of_dvd (t.natAbs ^ e) hpm, ← Nat.mul_mod, h0]
        have hdvd_nat : p ∣ c * t.natAbs ^ e := Nat.dvd_of_mod_eq_zero hm1
        rw [hte]
        exact_mod_cast hdvd_nat
      have h8u : u ^ 8 = (u.natAbs : ℤ) ^ 8 := by rw [show (8 : ℕ) = 2 * 4 by rfl, pow_mul, pow_mul, Int.natAbs_sq]
      have h8v : v ^ 8 = (v.natAbs : ℤ) ^ 8 := by rw [show (8 : ℕ) = 2 * 4 by rfl, pow_mul, pow_mul, Int.natAbs_sq]
      have h4w : w ^ 4 = (w.natAbs : ℤ) ^ 4 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, Int.natAbs_sq]
      rcases hbad.2 with (⟨h1, h2⟩ | ⟨h1, h3⟩) | ⟨h2, h3⟩
      · exact hp12 ⟨to_dvd c1 0 u 8 h8u h1, to_dvd c2 0 v 8 h8v h2⟩
      · exact hp13 ⟨to_dvd c1 0 u 8 h8u h1, to_dvd c3 0 w 4 h4w h3⟩
      · exact hp23 ⟨to_dvd c2 0 v 8 h8v h2, to_dvd c3 0 w 4 h4w h3⟩
  · exact hneq hmod_eq

/-- Pythagorean 2-descent split for `(p1 * u^4)^2 + (2 * q2 * v^4)^2 = w^4` with `q2` an odd prime power. -/
theorem pythagorean_split {p1 q2 u v w : ℤ} {q : ℕ}
    (_hp1_pos : 0 < p1) (hp1_odd : p1 % 2 = 1)
    (hq : q.Prime) (hqodd : q ≠ 2) (hq2_pos : 0 < q2) (hq2_dvd : q2 ∣ (q : ℤ) ^ 4)
    (hu : 0 < u) (hv : 0 < v) (hw : 0 < w) (hu_odd : u % 2 = 1)
    (hcop : IsCoprime (p1 * u ^ 4) (2 * q2 * v ^ 4))
    (heq : (p1 * u ^ 4) ^ 2 + (2 * q2 * v ^ 4) ^ 2 = w ^ 4) :
    ∃ r s : ℤ, 0 < r ∧ 0 < s ∧ IsCoprime r s ∧ (r % 2 = 0 ∧ s % 2 = 1 ∨ r % 2 = 1 ∧ s % 2 = 0) ∧
      ((IsCoprime (q2 * r ^ 4) (s ^ 4) ∧ p1 * u ^ 4 = (q2 * r ^ 4) ^ 2 - (s ^ 4) ^ 2 ∧ w ^ 2 = (q2 * r ^ 4) ^ 2 + (s ^ 4) ^ 2) ∨
       (IsCoprime (r ^ 4) (q2 * s ^ 4) ∧ p1 * u ^ 4 = (r ^ 4) ^ 2 - (q2 * s ^ 4) ^ 2 ∧ w ^ 2 = (r ^ 4) ^ 2 + (q2 * s ^ 4) ^ 2)) := by
  have hodd : (p1 * u ^ 4) % 2 = 1 := by
    rw [Int.mul_emod, hp1_odd, one_mul]
    obtain ⟨k, rfl⟩ : ∃ k, u = 2 * k + 1 := ⟨u / 2, by omega⟩
    have : (2 * k + 1) ^ 4 = 2 * (8 * k ^ 4 + 16 * k ^ 3 + 12 * k ^ 2 + 4 * k) + 1 := by ring
    omega
  have hpt : PythagoreanTriple (p1 * u ^ 4) (2 * q2 * v ^ 4) (w ^ 2) := by
    delta PythagoreanTriple; linear_combination heq
  obtain ⟨m, n, hm1, hm2, hm3, hm4, hm5, hm6⟩ :=
    hpt.coprime_classification' (Int.isCoprime_iff_gcd_eq_one.mp hcop) hodd (sq_pos_of_ne_zero hw.ne')
  have hmn : m * n = q2 * v ^ 4 := by linarith
  have hm0 : 0 < m := by
    apply lt_of_le_of_ne hm6
    rintro rfl; simp at hmn; nlinarith [pow_pos hv 4]
  have hn0 : 0 < n := by nlinarith [pow_pos hv 4]
  have hcop_mn : IsCoprime m n := Int.isCoprime_iff_gcd_eq_one.mpr hm4
  have hqz : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq
  have hsplit_q : (∃ r s : ℤ, 0 < r ∧ 0 < s ∧ m = q2 * r ^ 4 ∧ n = s ^ 4) ∨
      (∃ r s : ℤ, 0 < r ∧ 0 < s ∧ m = r ^ 4 ∧ n = q2 * s ^ 4) := by
    by_cases hqm : (q : ℤ) ∣ m
    · left
      have hqn : ¬ (q : ℤ) ∣ n := fun h => hqz.not_isUnit (hcop_mn.isUnit_of_dvd' hqm h)
      have hcop_nq2 : IsCoprime n q2 :=
        ((hqz.coprime_iff_not_dvd.mpr hqn).symm.pow_right (n := 4)).of_isCoprime_of_dvd_right hq2_dvd
      obtain ⟨s, hs, rfl⟩ := fourth_power_of_coprime_mul hn0 hm0 hq2_pos hv.ne' hcop_mn.symm hcop_nq2
        (mul_comm m n ▸ hmn)
      have hq2m : q2 ∣ m := hcop_nq2.symm.dvd_of_dvd_mul_right ⟨v ^ 4, hmn⟩
      obtain ⟨m', rfl⟩ := hq2m
      have hm'0 : 0 < m' := by nlinarith
      have hm's : m' * s ^ 4 = v ^ 4 := by nlinarith
      have hcop_m's : IsCoprime m' (s ^ 4) := hcop_mn.of_mul_left_right
      obtain ⟨r, hr, rfl⟩ := fourth_power_of_coprime_mul hm'0 (pow_pos hs 4) one_pos hv.ne' hcop_m's
        (isCoprime_one_right) (by linarith)
      exact ⟨r, s, hr, hs, rfl, rfl⟩
    · right
      have hcop_mq2 : IsCoprime m q2 :=
        ((hqz.coprime_iff_not_dvd.mpr hqm).symm.pow_right (n := 4)).of_isCoprime_of_dvd_right hq2_dvd
      obtain ⟨r, hr, rfl⟩ := fourth_power_of_coprime_mul hm0 hn0 hq2_pos hv.ne' hcop_mn hcop_mq2 hmn
      have hq2n : q2 ∣ n := hcop_mq2.symm.dvd_of_dvd_mul_left ⟨v ^ 4, hmn⟩
      obtain ⟨n', rfl⟩ := hq2n
      have hn'0 : 0 < n' := by nlinarith
      have hrn' : n' * r ^ 4 = v ^ 4 := by nlinarith
      have hcop_n'r : IsCoprime n' (r ^ 4) := hcop_mn.symm.of_mul_left_right
      obtain ⟨s, hs, rfl⟩ := fourth_power_of_coprime_mul hn'0 (pow_pos hr 4) one_pos hv.ne' hcop_n'r
        isCoprime_one_right (by linarith)
      exact ⟨r, s, hr, hs, rfl, rfl⟩
  have hq2_odd : q2 % 2 = 1 := by
    have hq_odd : (q : ℤ) % 2 = 1 := by
      have := hq.eq_two_or_odd.resolve_left hqodd; exact_mod_cast this
    have h2n : ¬ (2 : ℤ) ∣ q2 := by
      intro h2
      have h2q : (2 : ℤ) ∣ (q : ℤ) ^ 4 := dvd_trans h2 hq2_dvd
      have h2q' : (2 : ℤ) ∣ (q : ℤ) := (Nat.prime_iff_prime_int.mp Nat.prime_two).dvd_of_dvd_pow h2q
      omega
    omega
  have par4 : ∀ t : ℤ, (t ^ 4) % 2 = t % 2 := by
    intro t
    rcases Int.emod_two_eq_zero_or_one t with h0 | h1
    · obtain ⟨k, rfl⟩ := Int.dvd_of_emod_eq_zero h0
      have : (2 * k) ^ 4 = 2 * (8 * k ^ 4) := by ring
      omega
    · obtain ⟨k, rfl⟩ : ∃ k, t = 2 * k + 1 := ⟨t / 2, by omega⟩
      have : (2 * k + 1) ^ 4 = 2 * (8 * k ^ 4 + 16 * k ^ 3 + 12 * k ^ 2 + 4 * k) + 1 := by ring
      omega
  rcases hsplit_q with ⟨r, s, hr, hs, rfl, rfl⟩ | ⟨r, s, hr, hs, rfl, rfl⟩
  · have hcop_rs : IsCoprime r s :=
      isCoprime_of_pow_right (by decide) (isCoprime_of_pow_left (by decide) (hcop_mn.of_mul_left_right))
    have hpar_rs : r % 2 = 0 ∧ s % 2 = 1 ∨ r % 2 = 1 ∧ s % 2 = 0 := by
      rw [Int.mul_emod, hq2_odd, one_mul, Int.emod_emod, par4 r, par4 s] at hm5
      exact hm5
    exact ⟨r, s, hr, hs, hcop_rs, hpar_rs, Or.inl ⟨hcop_mn, hm1, hm3⟩⟩
  · have hcop_rs : IsCoprime r s :=
      isCoprime_of_pow_right (by decide) (isCoprime_of_pow_left (by decide) (hcop_mn.of_mul_right_right))
    have hpar_rs : r % 2 = 0 ∧ s % 2 = 1 ∨ r % 2 = 1 ∧ s % 2 = 0 := by
      rw [Int.mul_emod, hq2_odd, one_mul, Int.emod_emod, par4 r, par4 s] at hm5
      exact hm5
    exact ⟨r, s, hr, hs, hcop_rs, hpar_rs, Or.inr ⟨hcop_mn, hm1, hm3⟩⟩

/-- Kernel-checked local obstruction for Pythagorean descent branch `(c_m*r^4)^2 ± (c_n*s^4)^2`. -/
def pythLocalUnsat (cm cn p1 m : Nat) (signNeg : Bool) : Bool :=
  let p4s := ((List.range m).map (fun x => modPow4 x m)).eraseDups
  let u4s := ((List.range m).filter (fun x => m % 2 == 1 || x % 2 == 1)).map (fun x => modPow4 x m) |>.eraseDups
  let w2s := ((List.range m).filter (fun x => m % 2 == 1 || x % 2 == 1)).map (fun x => x * x % m) |>.eraseDups
  p4s.all fun r4 => p4s.all fun s4 =>
    let skip := (m % 2 == 0 && r4 % 2 == s4 % 2) ||
                (m % 3 == 0 && (cm * r4) % 3 == 0 && (cn * s4) % 3 == 0)
    if skip then true else
      let mm := cm * r4 % m
      let nn := cn * s4 % m
      let diff := if signNeg then (nn * nn + m * m - mm * mm % m) % m
                  else (mm * mm + m * m - nn * nn % m) % m
      let sum := (mm * mm + nn * nn) % m
      !(u4s.any (fun u4 => p1 * u4 % m == diff) && w2s.any (fun w2 => w2 == sum))

private lemma nat_mod_sub_eq {a b x m : Nat} (hm : 0 < m)
    (hadd : (x + b) % m = a % m) (hx : x < m) (hb : b < m) :
    x = (a + m * m - b) % m := by
  have hdiv : m * (a / m) + a % m = a := Nat.div_add_mod a m
  have hmm : m * m = m * (m - 1) + m := by
    rcases Nat.exists_eq_succ_of_ne_zero hm.ne' with ⟨k, rfl⟩
    simp [Nat.mul_succ]
  have hdist : m * (a / m + (m - 1)) = m * (a / m) + m * (m - 1) := Nat.mul_add _ _ _
  have h1 : a + m * m - b = m * (a / m + (m - 1)) + (a % m + m - b) := by omega
  rw [h1, Nat.mul_add_mod]
  have ha : a % m < m := Nat.mod_lt _ hm
  have hxb : x + b = a % m ∨ x + b = a % m + m := by
    by_cases hlt : x + b < m
    · left; rw [Nat.mod_eq_of_lt hlt] at hadd; exact hadd
    · right; rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hadd; omega
  by_cases hle : b ≤ a % m
  · have h2 : a % m + m - b = m + (a % m - b) := by omega
    rw [h2, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    omega
  · rw [Nat.mod_eq_of_lt (by omega)]
    omega

theorem close_pythagorean_local {cm cn p1 m : Nat} {signNeg : Bool} {r s u w : ℤ}
    (hm : 0 < m)
    (hcheck : pythLocalUnsat cm cn p1 m signNeg = true)
    (hcop_mn : IsCoprime ((cm : ℤ) * r ^ 4) ((cn : ℤ) * s ^ 4))
    (hpar : r % 2 = 0 ∧ s % 2 = 1 ∨ r % 2 = 1 ∧ s % 2 = 0)
    (hu_odd : u % 2 = 1) (hw_odd : w % 2 = 1)
    (hdiff : if signNeg then (p1 : ℤ) * u ^ 4 = ((cn : ℤ) * s ^ 4) ^ 2 - ((cm : ℤ) * r ^ 4) ^ 2
             else (p1 : ℤ) * u ^ 4 = ((cm : ℤ) * r ^ 4) ^ 2 - ((cn : ℤ) * s ^ 4) ^ 2)
    (hsum : w ^ 2 = ((cm : ℤ) * r ^ 4) ^ 2 + ((cn : ℤ) * s ^ 4) ^ 2) : False := by
  unfold pythLocalUnsat at hcheck
  have mem_p4 : ∀ t : Nat, t ^ 4 % m ∈ ((List.range m).map (fun x => modPow4 x m)).eraseDups := by
    intro t
    rw [List.mem_eraseDups]
    exact List.mem_map.mpr ⟨t % m, List.mem_range.mpr (Nat.mod_lt _ hm), by rw [modPow4_eq, ← Nat.pow_mod]⟩
  have hr_mem := mem_p4 r.natAbs
  have hs_mem := mem_p4 s.natAbs
  have hstep := List.all_eq_true.mp (List.all_eq_true.mp hcheck _ hr_mem) _ hs_mem
  have pow4_mod2 : ∀ t : Nat, t ^ 4 % 2 = t % 2 := by
    intro t
    rw [Nat.pow_mod]
    rcases Nat.mod_two_eq_zero_or_one t with h | h <;> simp [h]
  have hnot_skip : ((m % 2 == 0 && (r.natAbs ^ 4 % m) % 2 == (s.natAbs ^ 4 % m) % 2) ||
      (m % 3 == 0 && (cm * (r.natAbs ^ 4 % m)) % 3 == 0 && (cn * (s.natAbs ^ 4 % m)) % 3 == 0)) = false := by
    simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, beq_eq_false_iff_ne, ne_eq]
    constructor
    · by_cases hm2 : m % 2 = 0
      · right
        have h2m : 2 ∣ m := Nat.dvd_of_mod_eq_zero hm2
        rw [Nat.mod_mod_of_dvd _ h2m, Nat.mod_mod_of_dvd _ h2m, pow4_mod2, pow4_mod2]
        rcases hpar with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
      · left; exact hm2
    · by_cases hm3 : m % 3 = 0
      · have h3m : 3 ∣ m := Nat.dvd_of_mod_eq_zero hm3
        by_contra h
        push Not at h
        have h4 : ∀ t : ℤ, t ^ 4 = (t.natAbs : ℤ) ^ 4 := fun t => by
          rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, Int.natAbs_sq]
        have hmod3 : ∀ (c : Nat) (t : ℤ), (c * (t.natAbs ^ 4 % m)) % 3 = 0 → (3 : ℤ) ∣ (c : ℤ) * t ^ 4 := by
          intro c t ht
          have h1 : (c * t.natAbs ^ 4) % 3 = 0 := by
            rw [Nat.mul_mod, ← Nat.mod_mod_of_dvd (t.natAbs ^ 4) h3m, ← Nat.mul_mod]
            exact ht
          have h2 : 3 ∣ c * t.natAbs ^ 4 := Nat.dvd_of_mod_eq_zero h1
          rw [h4 t]
          exact_mod_cast h2
        have h3m1 := hmod3 cm r h.1.2
        have h3n1 := hmod3 cn s h.2
        have := hcop_mn.isUnit_of_dvd' h3m1 h3n1
        have := Int.isUnit_iff.mp this; omega
      · left; left; exact hm3
  rw [hnot_skip] at hstep
  simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_eq_true', Bool.and_eq_false_iff,
    List.any_eq_false] at hstep
  have h4 : ∀ t : ℤ, t ^ 4 = (t.natAbs : ℤ) ^ 4 := fun t => by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, Int.natAbs_sq]
  have h2 : ∀ t : ℤ, t ^ 2 = (t.natAbs : ℤ) ^ 2 := fun t => (Int.natAbs_sq t).symm
  have hu_in : u.natAbs ^ 4 % m ∈ (((List.range m).filter (fun x => m % 2 == 1 || x % 2 == 1)).map
      (fun x => modPow4 x m)).eraseDups := by
    rw [List.mem_eraseDups]
    refine List.mem_map.mpr ⟨u.natAbs % m, ?_, by rw [modPow4_eq, ← Nat.pow_mod]⟩
    rw [List.mem_filter, List.mem_range]
    refine ⟨Nat.mod_lt _ hm, ?_⟩
    by_cases hm2 : m % 2 = 1
    · simp [hm2]
    · have h2m : 2 ∣ m := Nat.dvd_of_mod_eq_zero (by omega)
      rw [Nat.mod_mod_of_dvd _ h2m]
      have : u.natAbs % 2 = 1 := by omega
      simp [this]
  have hw_in : w.natAbs ^ 2 % m ∈ (((List.range m).filter (fun x => m % 2 == 1 || x % 2 == 1)).map
      (fun x => x * x % m)).eraseDups := by
    rw [List.mem_eraseDups]
    refine List.mem_map.mpr ⟨w.natAbs % m, ?_, by rw [← sq, ← Nat.pow_mod]⟩
    rw [List.mem_filter, List.mem_range]
    refine ⟨Nat.mod_lt _ hm, ?_⟩
    by_cases hm2 : m % 2 = 1
    · simp [hm2]
    · have h2m : 2 ∣ m := Nat.dvd_of_mod_eq_zero (by omega)
      rw [Nat.mod_mod_of_dvd _ h2m]
      have : w.natAbs % 2 = 1 := by omega
      simp [this]
  have hmod_mm : cm * (r.natAbs ^ 4 % m) % m = cm * r.natAbs ^ 4 % m := by
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
  have hmod_nn : cn * (s.natAbs ^ 4 % m) % m = cn * s.natAbs ^ 4 % m := by
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
  rcases hstep with hdu | hsw
  · have hbad := hdu _ hu_in
    simp only [beq_iff_eq] at hbad
    apply hbad
    cases signNeg with
    | false =>
      simp only [Bool.false_eq_true, ite_false] at hdiff ⊢
      have hpos : ((cn : ℤ) * s ^ 4) ^ 2 ≤ ((cm : ℤ) * r ^ 4) ^ 2 := by
        have : 0 ≤ (p1 : ℤ) * u ^ 4 := by positivity
        linarith
      have hnat : p1 * u.natAbs ^ 4 + (cn * s.natAbs ^ 4) ^ 2 = (cm * r.natAbs ^ 4) ^ 2 := by
        rw [h4 u, h4 r, h4 s] at hdiff
        have : (p1 : ℤ) * (u.natAbs : ℤ) ^ 4 + ((cn : ℤ) * (s.natAbs : ℤ) ^ 4) ^ 2 =
            ((cm : ℤ) * (r.natAbs : ℤ) ^ 4) ^ 2 := by linarith
        exact_mod_cast this
      have hm_eq := congrArg (· % m) hnat
      rw [hmod_mm, hmod_nn]
      set A := (cm * r.natAbs ^ 4 % m) * (cm * r.natAbs ^ 4 % m)
      set B := (cn * s.natAbs ^ 4 % m) * (cn * s.natAbs ^ 4 % m)
      have hA : A % m = (cm * r.natAbs ^ 4) ^ 2 % m := by
        simp only [A, sq, Nat.mul_mod, Nat.mod_mod]
      have hB : B % m = (cn * s.natAbs ^ 4) ^ 2 % m := by
        simp only [B, sq, Nat.mul_mod, Nat.mod_mod]
      have hpu : (p1 * (u.natAbs ^ 4 % m)) % m = (p1 * u.natAbs ^ 4) % m := by
        rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
      rw [hpu]
      have hadd : ((p1 * u.natAbs ^ 4) % m + B % m) % m = A % m := by
        rw [hA, hB, ← Nat.add_mod, hm_eq]
      exact nat_mod_sub_eq hm hadd (Nat.mod_lt _ hm) (Nat.mod_lt _ hm)
    | true =>
      simp only [ite_true] at hdiff ⊢
      have hnat : p1 * u.natAbs ^ 4 + (cm * r.natAbs ^ 4) ^ 2 = (cn * s.natAbs ^ 4) ^ 2 := by
        rw [h4 u, h4 r, h4 s] at hdiff
        have : (p1 : ℤ) * (u.natAbs : ℤ) ^ 4 + ((cm : ℤ) * (r.natAbs : ℤ) ^ 4) ^ 2 =
            ((cn : ℤ) * (s.natAbs : ℤ) ^ 4) ^ 2 := by linarith
        exact_mod_cast this
      have hm_eq := congrArg (· % m) hnat
      rw [hmod_mm, hmod_nn]
      set A := (cn * s.natAbs ^ 4 % m) * (cn * s.natAbs ^ 4 % m)
      set B := (cm * r.natAbs ^ 4 % m) * (cm * r.natAbs ^ 4 % m)
      have hA : A % m = (cn * s.natAbs ^ 4) ^ 2 % m := by
        simp only [A, sq, Nat.mul_mod, Nat.mod_mod]
      have hB : B % m = (cm * r.natAbs ^ 4) ^ 2 % m := by
        simp only [B, sq, Nat.mul_mod, Nat.mod_mod]
      have hpu : (p1 * (u.natAbs ^ 4 % m)) % m = (p1 * u.natAbs ^ 4) % m := by
        rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
      rw [hpu]
      have hadd : ((p1 * u.natAbs ^ 4) % m + B % m) % m = A % m := by
        rw [hA, hB, ← Nat.add_mod, hm_eq]
      exact nat_mod_sub_eq hm hadd (Nat.mod_lt _ hm) (Nat.mod_lt _ hm)
  · have hbad := hsw _ hw_in
    simp only [beq_iff_eq] at hbad
    apply hbad
    rw [hmod_mm, hmod_nn]
    have hnat : w.natAbs ^ 2 = (cm * r.natAbs ^ 4) ^ 2 + (cn * s.natAbs ^ 4) ^ 2 := by
      rw [h2 w, h4 r, h4 s] at hsum; exact_mod_cast hsum
    have hm_eq := congrArg (· % m) hnat
    simpa [Nat.add_mod, Nat.mul_mod, Nat.pow_mod, sq] using hm_eq

/-- Second-level mod-16 obstruction for `p1 * u^4 = (r^4)^2 - (q2 * s^4)^2` when `p1` is an odd
    prime with `(p1 + 1) % 16 ≠ 0` and `p1 % 4 = 3` (closes `quartic_4` with `p1 = 7`). -/
theorem close_pythagorean_mod16 {p1 q2 r s u : ℤ} {p : ℕ}
    (hp : p.Prime) (hp1 : p1 = (p : ℤ)) (hp1_mod4 : p1 % 4 = 3) (hp1_mod16 : (p1 + 1) % 16 ≠ 0)
    (hq2_pos : 0 < q2) (hq2_odd : q2 % 2 = 1)
    (hr : 0 < r) (hs : 0 < s) (hu : 0 < u) (hu_odd : u % 2 = 1)
    (hcop : IsCoprime r (q2 * s))
    (hpar : r % 2 = 0 ∧ s % 2 = 1 ∨ r % 2 = 1 ∧ s % 2 = 0)
    (heq : p1 * u ^ 4 = (r ^ 4) ^ 2 - (q2 * s ^ 4) ^ 2) : False := by
  have hr_ev : r % 2 = 0 := by
    rcases hpar with ⟨h1, _⟩ | ⟨h1, h2⟩
    · exact h1
    · exfalso
      obtain ⟨kr, rfl⟩ : ∃ k, r = 2 * k + 1 := ⟨r / 2, by omega⟩
      obtain ⟨ks, rfl⟩ := Int.dvd_of_emod_eq_zero h2
      obtain ⟨ku, rfl⟩ : ∃ k, u = 2 * k + 1 := ⟨u / 2, by omega⟩
      have h1' : ((2 * kr + 1) ^ 4) ^ 2 % 4 = 1 := by
        have : ((2 * kr + 1) ^ 4) ^ 2 = 4 * (64 * kr ^ 8 + 256 * kr ^ 7 + 448 * kr ^ 6 + 448 * kr ^ 5 +
          280 * kr ^ 4 + 112 * kr ^ 3 + 28 * kr ^ 2 + 4 * kr) + 1 := by ring
        omega
      have h2' : (q2 * (2 * ks) ^ 4) ^ 2 % 4 = 0 := by
        have : (q2 * (2 * ks) ^ 4) ^ 2 = 4 * (64 * q2 ^ 2 * ks ^ 8) := by ring
        omega
      have h3' : (2 * ku + 1) ^ 4 % 4 = 1 := by
        have : (2 * ku + 1) ^ 4 = 4 * (4 * ku ^ 4 + 8 * ku ^ 3 + 6 * ku ^ 2 + 2 * ku) + 1 := by ring
        omega
      have h4' : (p1 * (2 * ku + 1) ^ 4) % 4 = 3 := by
        rw [Int.mul_emod, hp1_mod4, h3']; decide
      omega
  have hs_odd : s % 2 = 1 := by rcases hpar with ⟨_, h⟩ | ⟨h, _⟩; exact h; omega
  let m := r ^ 4
  let n := q2 * s ^ 4
  have hfac : (m - n) * (m + n) = p1 * u ^ 4 := by unfold m n; linear_combination -heq
  have hmn_pos : 0 < m + n := by unfold m n; positivity
  have hm_sub_pos : 0 < m - n := by
    have hpu : 0 < p1 * u ^ 4 := by
      have : (0 : ℤ) < p1 := by rw [hp1]; exact_mod_cast hp.pos
      positivity
    nlinarith
  have hcop_mn : IsCoprime m n := by
    unfold m n
    have h1 : IsCoprime r q2 := hcop.of_mul_right_left
    have h2 : IsCoprime r s := hcop.of_mul_right_right
    exact (h1.pow_left (m := 4)).mul_right (h2.pow (m := 4) (n := 4))
  have hcop_diff : IsCoprime (m - n) (m + n) := by
    rw [Int.isCoprime_iff_nat_coprime]
    by_contra hnc
    obtain ⟨q, hq, hq1, hq2'⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnc
    have q1 : (q : ℤ) ∣ m - n := Int.natCast_dvd.mpr hq1
    have q2' : (q : ℤ) ∣ m + n := Int.natCast_dvd.mpr hq2'
    have hqz : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq
    have hq2 : q ≠ 2 := by
      rintro rfl
      have hm2 : m % 2 = 0 := by
        obtain ⟨k, rfl⟩ := Int.dvd_of_emod_eq_zero hr_ev
        have : (2 * k) ^ 4 = 2 * (8 * k ^ 4) := by ring
        unfold m; omega
      have hn2 : n % 2 = 1 := by
        obtain ⟨k, rfl⟩ : ∃ k, s = 2 * k + 1 := ⟨s / 2, by omega⟩
        have hs4 : (2 * k + 1) ^ 4 % 2 = 1 := by
          have : (2 * k + 1) ^ 4 = 2 * (8 * k ^ 4 + 16 * k ^ 3 + 12 * k ^ 2 + 4 * k) + 1 := by ring
          omega
        unfold n; rw [Int.mul_emod, hq2_odd, hs4]; decide
      omega
    have hq_not2 : ¬ (q : ℤ) ∣ 2 := by
      intro h; have h2 : q ∣ 2 := by exact_mod_cast h
      have := Nat.le_of_dvd (by decide) h2; have := hq.two_le; omega
    have h2m : (q : ℤ) ∣ 2 * m := by convert dvd_add q1 q2' using 1; ring
    have h2n : (q : ℤ) ∣ 2 * n := by convert dvd_sub q2' q1 using 1; ring
    exact hqz.not_isUnit (hcop_mn.isUnit_of_dvd'
      ((hqz.dvd_or_dvd h2m).resolve_left hq_not2) ((hqz.dvd_or_dvd h2n).resolve_left hq_not2))
  have hpz : Prime p1 := hp1 ▸ Nat.prime_iff_prime_int.mp hp
  have hp1_pos : 0 < p1 := by rw [hp1]; exact_mod_cast hp.pos
  have hab : ∃ a b : ℤ, a % 2 = 1 ∧ b % 2 = 1 ∧ 2 * m = p1 * a ^ 4 + b ^ 4 := by
    have split_pair : ∀ x y : ℤ, 0 < x → 0 < y → IsCoprime x y → x * y = p1 * u ^ 4 →
        x + y = 2 * m → p1 ∣ x → ∃ a b : ℤ, a % 2 = 1 ∧ b % 2 = 1 ∧ 2 * m = p1 * a ^ 4 + b ^ 4 := by
      intro x y hx hy hxy hxyeq hsum hpx
      have hpy : ¬ p1 ∣ y := fun h => hpz.not_isUnit (hxy.isUnit_of_dvd' hpx h)
      have hcop_yp : IsCoprime y p1 := (hpz.coprime_iff_not_dvd.mpr hpy).symm
      obtain ⟨b, hb, hbeq⟩ := fourth_power_of_coprime_mul hy hx hp1_pos hu.ne'
        hxy.symm hcop_yp (mul_comm x y ▸ hxyeq)
      obtain ⟨k, hk⟩ := hpx
      have hk_pos : 0 < k := by nlinarith
      have hkb : k * b ^ 4 = u ^ 4 := by nlinarith
      have hcop_kb : IsCoprime k (b ^ 4) := by
        rw [hk, hbeq] at hxy; exact hxy.of_mul_left_right
      obtain ⟨a, _, rfl⟩ := fourth_power_of_coprime_mul hk_pos (pow_pos hb 4) one_pos hu.ne'
        hcop_kb isCoprime_one_right (by linarith)
      have hodd_ab : a % 2 = 1 ∧ b % 2 = 1 := by
        have hu4 : (a ^ 4 * b ^ 4) % 2 = 1 := by
          rw [hkb]
          obtain ⟨ku, rfl⟩ : ∃ k, u = 2 * k + 1 := ⟨u / 2, by omega⟩
          have : (2 * ku + 1) ^ 4 = 2 * (8 * ku ^ 4 + 16 * ku ^ 3 + 12 * ku ^ 2 + 4 * ku) + 1 := by ring
          omega
        rcases Int.emod_two_eq_zero_or_one a with ha0 | ha1 <;>
        rcases Int.emod_two_eq_zero_or_one b with hb0 | hb1
        · obtain ⟨ka, rfl⟩ := Int.dvd_of_emod_eq_zero ha0
          have : (2 * ka) ^ 4 * b ^ 4 = 2 * (8 * ka ^ 4 * b ^ 4) := by ring
          omega
        · obtain ⟨ka, rfl⟩ := Int.dvd_of_emod_eq_zero ha0
          have : (2 * ka) ^ 4 * b ^ 4 = 2 * (8 * ka ^ 4 * b ^ 4) := by ring
          omega
        · obtain ⟨kb, rfl⟩ := Int.dvd_of_emod_eq_zero hb0
          have : a ^ 4 * (2 * kb) ^ 4 = 2 * (8 * a ^ 4 * kb ^ 4) := by ring
          omega
        · exact ⟨ha1, hb1⟩
      exact ⟨a, b, hodd_ab.1, hodd_ab.2, by linear_combination -hsum + hk + hbeq⟩
    by_cases hpd : p1 ∣ m - n
    · exact split_pair (m - n) (m + n) hm_sub_pos hmn_pos hcop_diff hfac (by ring) hpd
    · have hpmn : p1 ∣ m + n := ((hpz.coprime_iff_not_dvd.mpr hpd)).dvd_of_dvd_mul_left ⟨u ^ 4, hfac⟩
      exact split_pair (m + n) (m - n) hmn_pos hm_sub_pos hcop_diff.symm (mul_comm (m - n) (m + n) ▸ hfac) (by ring) hpmn
  obtain ⟨a, b, ha, hb, heq2m⟩ := hab
  have h16m : (2 * m) % 16 = 0 := by
    obtain ⟨kr, rfl⟩ := Int.dvd_of_emod_eq_zero hr_ev
    have : 2 * (2 * kr) ^ 4 = 16 * (2 * kr ^ 4) := by ring
    unfold m; omega
  have odd_pow4_16 : ∀ t : ℤ, t % 2 = 1 → t ^ 4 % 16 = 1 := by
    intro t ht
    obtain ⟨k, rfl⟩ : ∃ k, t = 2 * k + 1 := ⟨t / 2, by omega⟩
    have hpar_k : 2 ∣ k * (k + 1) := by
      rcases Int.emod_two_eq_zero_or_one k with hk0 | hk1
      · obtain ⟨j, rfl⟩ := Int.dvd_of_emod_eq_zero hk0; exact ⟨j * (2 * j + 1), by ring⟩
      · obtain ⟨j, rfl⟩ : ∃ j, k = 2 * j + 1 := ⟨k / 2, by omega⟩; exact ⟨(2 * j + 1) * (j + 1), by ring⟩
    obtain ⟨j, hj⟩ := hpar_k
    have : (2 * k + 1) ^ 4 = 16 * (k ^ 4 + 2 * k ^ 3 + k ^ 2 + j) + 1 := by linear_combination 8 * hj
    omega
  have ha16 := odd_pow4_16 a ha
  have hb16 := odd_pow4_16 b hb
  have hmod16 : (p1 * a ^ 4 + b ^ 4) % 16 = (p1 + 1) % 16 := by
    rw [Int.add_emod, Int.mul_emod, ha16, hb16, mul_one, Int.emod_emod]
    omega
  rw [← heq2m, h16m] at hmod16
  exact hp1_mod16 hmod16.symm

/-- Compute `(n : ℕ).factorization p = e` from `n = p ^ e * m` with `¬ p ∣ m`. -/
theorem nat_factorization_eq {n p e m : ℕ} (hp : p.Prime) (hm : ¬ p ∣ m) (heq : n = p ^ e * m) :
    n.factorization p = e := by
  have hm0 : m ≠ 0 := fun h => hm (h ▸ dvd_zero p)
  rw [heq, Nat.factorization_mul (pow_ne_zero e hp.ne_zero) hm0,
      Nat.factorization_pow, FunLike.coe_add, Pi.add_apply,
      FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      hp.factorization_self, mul_one, Nat.factorization_eq_zero_of_not_dvd hm, add_zero]

/-- If `q` is prime and distinct from every prime in `ps` where `n ∣ ps.prod ^ k`, then `n.factorization q = 0`. -/
theorem factorization_eq_zero_of_dvd_prod {n q : ℕ} (hq : q.Prime) :
    ∀ (ps : List ℕ) (k : ℕ), (∀ p ∈ ps, p.Prime ∧ q ≠ p) → n ∣ ps.prod ^ k → n.factorization q = 0 := by
  intro ps k hall hdvd
  apply Nat.factorization_eq_zero_of_not_dvd
  intro hqn
  have hqp : q ∣ ps.prod := hq.dvd_of_dvd_pow (dvd_trans hqn hdvd)
  have hnd : ∀ (l : List ℕ), (∀ p ∈ l, p.Prime ∧ q ≠ p) → ¬ q ∣ l.prod := by
    intro l
    induction l with
    | nil =>
      intro _ h
      simp only [List.prod_nil] at h
      exact hq.not_dvd_one h
    | cons p rest ih =>
      intro hl h
      simp only [List.prod_cons] at h
      rcases hq.dvd_mul.mp h with h1 | h2
      · have ⟨hp, hne⟩ := hl p (by simp)
        exact hne ((Nat.prime_dvd_prime_iff_eq hq hp).mp h1)
      · exact ih (fun r hr => hl r (by simp [hr])) h2
  exact hnd ps hall hqp

/-- If `4 ∤ d` and `4 ∣ d * v^4`, then `2 ∣ v`. -/
theorem even_of_four_dvd_mul_pow4 {d v : ℤ} (hd : ¬ (4 : ℤ) ∣ d) (h : (4 : ℤ) ∣ d * v ^ 4) :
    (2 : ℤ) ∣ v := by
  rcases Int.emod_two_eq_zero_or_one v with h0 | h1
  · exact Int.dvd_of_emod_eq_zero h0
  · exfalso
    obtain ⟨k, rfl⟩ : ∃ k, v = 2 * k + 1 := ⟨v / 2, by omega⟩
    have h4 : (2 * k + 1) ^ 4 % 4 = 1 := by
      have : (2 * k + 1) ^ 4 = 4 * (4 * k ^ 4 + 8 * k ^ 3 + 6 * k ^ 2 + 2 * k) + 1 := by ring
      omega
    obtain ⟨t, ht⟩ := h
    have hdm : (d * (2 * k + 1) ^ 4) % 4 = 0 := by omega
    rw [Int.mul_emod, h4, mul_one, Int.emod_emod] at hdm
    exact hd (Int.dvd_of_emod_eq_zero hdm)

/-- Zero-allocation pure-`ℕ` countdown checking no `2 ≤ p < k` satisfies `p^4 ∣ B`. -/
def allNoPow4 (B : ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 => (k < 2 || B % k ^ 4 != 0) && allNoPow4 B k

private theorem allNoPow4_spec {B : ℕ} :
    ∀ {lim : ℕ}, allNoPow4 B lim = true → ∀ p : ℕ, p < lim → p < 2 ∨ B % p ^ 4 ≠ 0
  | 0, _, _, hp => absurd hp (Nat.not_lt_zero _)
  | k + 1, h, p, hp => by
    simp only [allNoPow4, Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hp with hlt | rfl
    · exact allNoPow4_spec h.2 p hlt
    · simpa only [Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] using h.1

/-- Fourth-power-free check for positive concrete `B` via zero-alloc `decide +kernel`. -/
theorem not_pow4_dvd_of_check {B lim : ℕ} (hB : 0 < B) (hlim : B < lim ^ 4)
    (hchk : allNoPow4 B lim = true) :
    ∀ p : ℕ, p.Prime → ¬ (p : ℤ) ^ 4 ∣ (B : ℤ) := by
  intro p hp h4
  have h4n : p ^ 4 ∣ B := by exact_mod_cast h4
  have hle : p ^ 4 ≤ B := Nat.le_of_dvd hB h4n
  have hlt : p < lim := by
    by_contra hge
    have : lim ^ 4 ≤ p ^ 4 := Nat.pow_le_pow_left (by omega) 4
    omega
  rcases allNoPow4_spec hchk p hlt with hlt2 | hne
  · exact absurd hp.two_le (by omega)
  · exact hne (Nat.mod_eq_zero_of_dvd h4n)

/-- Product of `p ^ e` over a list of `(p, e)` prime-power pairs. -/
def powListProd : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (p, e) :: rest => p ^ e * powListProd rest

private theorem powListProd_pos : ∀ ps : List (ℕ × ℕ), (∀ pe ∈ ps, pe.1.Prime) → 0 < powListProd ps
  | [], _ => Nat.one_pos
  | (p, e) :: rest, h =>
    Nat.mul_pos (Nat.pow_pos (h (p, e) (by simp)).pos)
      (powListProd_pos rest (fun x hx => h x (by simp [hx])))

private theorem powListProd_fact_out : ∀ (ps : List (ℕ × ℕ)),
    (∀ pe ∈ ps, pe.1.Prime) → ∀ q : ℕ, q.Prime → (∀ pe ∈ ps, q ≠ pe.1) →
    (powListProd ps).factorization q = 0 := by
  intro ps
  induction ps with
  | nil => intro _ _ _ _; simp [powListProd]
  | cons hd rest ih =>
    rcases hd with ⟨p, e⟩
    intro hp q hq hqne
    have hp0 : p.Prime := hp (p, e) (by simp)
    have hrest_p : ∀ y ∈ rest, y.1.Prime := fun y hy => hp y (by simp [hy])
    have hrest_pos : powListProd rest ≠ 0 := (powListProd_pos rest hrest_p).ne'
    rw [powListProd, Nat.factorization_mul (pow_ne_zero e hp0.ne_zero) hrest_pos,
        Nat.factorization_pow, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply,
        smul_eq_mul, Nat.factorization_eq_zero_of_not_dvd (by
          intro hdvd; exact hqne (p, e) (by simp) ((Nat.prime_dvd_prime_iff_eq hq hp0).mp hdvd)),
        mul_zero, zero_add]
    exact ih hrest_p q hq (fun y hy => hqne y (by simp [hy]))

private theorem powListProd_fact_mem : ∀ (ps : List (ℕ × ℕ)),
    (∀ pe ∈ ps, pe.1.Prime) → (ps.map Prod.fst).Nodup →
    ∀ pe ∈ ps, (powListProd ps).factorization pe.1 = pe.2 := by
  intro ps
  induction ps with
  | nil => intro _ _ pe h; cases h
  | cons hd rest ih =>
    rcases hd with ⟨p, e⟩
    intro hp hnd x hx
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
    have hp0 : p.Prime := hp (p, e) (by simp)
    have hrest_p : ∀ y ∈ rest, y.1.Prime := fun y hy => hp y (by simp [hy])
    have hrest_pos : powListProd rest ≠ 0 := (powListProd_pos rest hrest_p).ne'
    rw [powListProd, Nat.factorization_mul (pow_ne_zero e hp0.ne_zero) hrest_pos,
        Nat.factorization_pow, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply,
        smul_eq_mul]
    rcases List.mem_cons.mp hx with rfl | hmem
    · rw [hp0.factorization_self, mul_one,
          powListProd_fact_out rest hrest_p p hp0 (fun y hy heq => hnd.1 ⟨y, hy, heq.symm⟩), add_zero]
    · have hne : x.1 ≠ p := fun heq => hnd.1 ⟨x, hmem, heq⟩
      have hx_p : x.1.Prime := hrest_p x hmem
      rw [Nat.factorization_eq_zero_of_not_dvd (by
            intro hdvd; exact hne ((Nat.prime_dvd_prime_iff_eq hx_p hp0).mp hdvd)),
          mul_zero, zero_add]
      exact ih hrest_p hnd.2 x hmem

/-- Parameterized Boyer-Moore resolver: prove `d = (target : ℤ)` from prime valuations at `ps`
    and zero outside `ps` in a single application (replacing 25 lines per variable per leaf). -/
theorem eq_of_powListProd {d : ℤ} {target : ℕ} (hd : 0 < d)
    (ps : List (ℕ × ℕ))
    (hprimes : ∀ p ∈ ps.map Prod.fst, p.Prime)
    (hnodup : (ps.map Prod.fst).Nodup)
    (hvals : ∀ pe ∈ ps, d.natAbs.factorization pe.1 = pe.2)
    (hout : ∀ q : ℕ, q.Prime → (∀ p ∈ ps.map Prod.fst, q ≠ p) → d.natAbs.factorization q = 0)
    (hprod : powListProd ps = target) :
    d = (target : ℤ) := by
  have hp_pe : ∀ pe ∈ ps, pe.1.Prime := fun pe hpe => hprimes pe.1 (List.mem_map.mpr ⟨pe, hpe, rfl⟩)
  have hnat : d.natAbs = target := by
    rw [← hprod]
    apply Nat.eq_of_factorization_eq (Int.natAbs_pos.mpr hd.ne').ne' (powListProd_pos ps hp_pe).ne'
    intro q
    by_cases hq : q.Prime
    · by_cases hmem : ∃ pe ∈ ps, q = pe.1
      · obtain ⟨pe, hpe, rfl⟩ := hmem
        rw [hvals pe hpe, powListProd_fact_mem ps hp_pe hnodup pe hpe]
      · push Not at hmem
        have hout_q : ∀ p ∈ ps.map Prod.fst, q ≠ p := by
          intro p hp; obtain ⟨pe, hpe, rfl⟩ := List.mem_map.mp hp; exact hmem pe hpe
        rw [hout q hq hout_q, powListProd_fact_out ps hp_pe q hq hmem]
    · rw [Nat.factorization_eq_zero_of_not_prime _ hq, Nat.factorization_eq_zero_of_not_prime _ hq]
  omega

/-- Symmetry quotient for the two `both_odd` covering branches via `(d1, u) ↔ (d2, v)`. -/
theorem close_both_odd_symm {A B d1 d2 d3 u v w z : ℤ} {ps : List ℕ}
    (hd1 : 0 < d1) (hd2 : 0 < d2) (hu : 0 < u) (hv : 0 < v)
    (hcov : d1 ^ 2 * u ^ 8 + d2 ^ 2 * v ^ 8 = 2 * d3 * w ^ 4)
    (hprod : A * d1 * d2 * d3 * (u * v * w) ^ 4 = B * z ^ 4)
    (hf1 : ∀ p : ℕ, p.Prime → ¬ (p : ℤ) ^ 4 ∣ d1)
    (hf2 : ∀ p : ℕ, p.Prime → ¬ (p : ℤ) ^ 4 ∣ d2)
    (hodd_cop : ∀ p : ℕ, p.Prime → p ≠ 2 →
      ¬ ((p : ℤ) ∣ d1 * u ^ 4 ∧ (p : ℤ) ∣ d2 * v ^ 4) ∧
      ¬ ((p : ℤ) ∣ d1 * u ^ 4 ∧ (p : ℤ) ∣ d3 * w ^ 4) ∧
      ¬ ((p : ℤ) ∣ d2 * v ^ 4 ∧ (p : ℤ) ∣ d3 * w ^ 4))
    (hno : ∀ q : ℕ, q.Prime → (∀ p ∈ ps, q ≠ p) →
      d1.natAbs.factorization q = 0 ∧ d2.natAbs.factorization q = 0 ∧ d3.natAbs.factorization q = 0)
    (hbo : (d1 % 4 = 2 ∧ u % 2 = 1 ∧ (4 : ℤ) ∣ d2 * v ^ 4) ∨
           (d2 % 4 = 2 ∧ v % 2 = 1 ∧ (4 : ℤ) ∣ d1 * u ^ 4))
    (hclose : ∀ d1' d2' u' v' : ℤ, 0 < d1' → 0 < d2' → 0 < u' → 0 < v' →
      d1' ^ 2 * u' ^ 8 + d2' ^ 2 * v' ^ 8 = 2 * d3 * w ^ 4 →
      A * d1' * d2' * d3 * (u' * v' * w) ^ 4 = B * z ^ 4 →
      (∀ p : ℕ, p.Prime → ¬ (p : ℤ) ^ 4 ∣ d1') →
      (∀ p : ℕ, p.Prime → ¬ (p : ℤ) ^ 4 ∣ d2') →
      (∀ p : ℕ, p.Prime → p ≠ 2 →
        ¬ ((p : ℤ) ∣ d1' * u' ^ 4 ∧ (p : ℤ) ∣ d2' * v' ^ 4) ∧
        ¬ ((p : ℤ) ∣ d1' * u' ^ 4 ∧ (p : ℤ) ∣ d3 * w ^ 4) ∧
        ¬ ((p : ℤ) ∣ d2' * v' ^ 4 ∧ (p : ℤ) ∣ d3 * w ^ 4)) →
      (∀ q : ℕ, q.Prime → (∀ p ∈ ps, q ≠ p) →
        d1'.natAbs.factorization q = 0 ∧ d2'.natAbs.factorization q = 0 ∧ d3.natAbs.factorization q = 0) →
      d1' % 4 = 2 → u' % 2 = 1 → (4 : ℤ) ∣ d2' * v' ^ 4 → False) : False := by
  rcases hbo with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · exact hclose d1 d2 u v hd1 hd2 hu hv hcov hprod hf1 hf2 hodd_cop hno h1 h2 h3
  · refine hclose d2 d1 v u hd2 hd1 hv hu (by linear_combination hcov)
      (by linear_combination hprod) hf2 hf1 ?_ ?_ h1 h2 h3
    · intro p hp hne
      have hc := hodd_cop p hp hne
      exact ⟨fun ⟨a, b⟩ => hc.1 ⟨b, a⟩, hc.2.2, hc.2.1⟩
    · intro q hq hne
      have hn := hno q hq hne
      exact ⟨hn.2.1, hn.1, hn.2.2⟩

/-- Parameterized primitivity lift for `close_local_mod` from `hodd_cop`. -/
theorem prim_mod_of_odd_cop {d1 d2 d3 u_full v_full u_v v_v w : ℤ} {c1 c2 c3 g m p : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (hpm : p ∣ m)
    (hcop : ¬ ((p : ℤ) ∣ d1 * u_full ^ 4 ∧ (p : ℤ) ∣ d2 * v_full ^ 4) ∧
            ¬ ((p : ℤ) ∣ d1 * u_full ^ 4 ∧ (p : ℤ) ∣ d3 * w ^ 4) ∧
            ¬ ((p : ℤ) ∣ d2 * v_full ^ 4 ∧ (p : ℤ) ∣ d3 * w ^ 4))
    (he1 : (d1 * u_full ^ 4) ^ 2 = ((c1 : ℤ) * u_v ^ 8) * (g : ℤ))
    (he2 : (d2 * v_full ^ 4) ^ 2 = ((c2 : ℤ) * v_v ^ 8) * (g : ℤ))
    (he3 : 2 * (d3 * w ^ 4) = ((c3 : ℤ) * w ^ 4) * (g : ℤ)) :
    p ∣ m ∧
    ¬ ((p : ℤ) ∣ (c1 : ℤ) * u_v ^ 8 ∧ (p : ℤ) ∣ (c2 : ℤ) * v_v ^ 8) ∧
    ¬ ((p : ℤ) ∣ (c1 : ℤ) * u_v ^ 8 ∧ (p : ℤ) ∣ (c3 : ℤ) * w ^ 4) ∧
    ¬ ((p : ℤ) ∣ (c2 : ℤ) * v_v ^ 8 ∧ (p : ℤ) ∣ (c3 : ℤ) * w ^ 4) := by
  have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have h2p : ¬ (p : ℤ) ∣ 2 := by
    intro h; have h2 : p ∣ 2 := by exact_mod_cast h
    have hle := Nat.le_of_dvd (by decide) h2; have hge := hp.two_le; omega
  have to1 : (p : ℤ) ∣ (c1 : ℤ) * u_v ^ 8 → (p : ℤ) ∣ d1 * u_full ^ 4 := fun h =>
    hpz.dvd_of_dvd_pow (dvd_trans h ⟨(g : ℤ), he1⟩)
  have to2 : (p : ℤ) ∣ (c2 : ℤ) * v_v ^ 8 → (p : ℤ) ∣ d2 * v_full ^ 4 := fun h =>
    hpz.dvd_of_dvd_pow (dvd_trans h ⟨(g : ℤ), he2⟩)
  have to3 : (p : ℤ) ∣ (c3 : ℤ) * w ^ 4 → (p : ℤ) ∣ d3 * w ^ 4 := fun h =>
    (hpz.dvd_or_dvd (dvd_trans h ⟨(g : ℤ), he3⟩)).resolve_left h2p
  exact ⟨hpm, fun ⟨a, b⟩ => hcop.1 ⟨to1 a, to2 b⟩,
    fun ⟨a, b⟩ => hcop.2.1 ⟨to1 a, to3 b⟩, fun ⟨a, b⟩ => hcop.2.2 ⟨to2 a, to3 b⟩⟩

/-- Parameterized coprimality lift for `close_sophie_germain` from `hodd_cop`. -/
theorem coprime_sg_of_odd_cop {da db a_v b_v sa sb : ℤ}
    (ha_odd : a_v % 2 = 1)
    (hodd_cop : ∀ q : ℕ, q.Prime → q ≠ 2 → ¬ ((q : ℤ) ∣ da * (sa * a_v) ^ 4 ∧ (q : ℤ) ∣ db * (sb * b_v) ^ 4)) :
    IsCoprime a_v (2 * b_v) := by
  rw [Int.isCoprime_iff_nat_coprime]
  by_contra hnc
  obtain ⟨q, hq, hqa, hqb⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnc
  have q1 : (q : ℤ) ∣ a_v := Int.natCast_dvd.mpr hqa
  have q2 : (q : ℤ) ∣ 2 * b_v := Int.natCast_dvd.mpr hqb
  have hq2 : q ≠ 2 := by rintro rfl; obtain ⟨t, ht⟩ := q1; omega
  have hqz : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq
  have hq_not2 : ¬ (q : ℤ) ∣ 2 := by
    intro h; have h2 : q ∣ 2 := by exact_mod_cast h
    have hle := Nat.le_of_dvd (by decide) h2; have hge := hq.two_le; omega
  have q_b : (q : ℤ) ∣ b_v := (hqz.dvd_or_dvd q2).resolve_left hq_not2
  exact hodd_cop q hq hq2
    ⟨dvd_mul_of_dvd_right (dvd_pow (dvd_mul_of_dvd_right q1 sa) (by decide : 4 ≠ 0)) da,
     dvd_mul_of_dvd_right (dvd_pow (dvd_mul_of_dvd_right q_b sb) (by decide : 4 ≠ 0)) db⟩

/-- Parameterized coprimality lift for `pythagorean_split` from `hodd_cop`. -/
theorem coprime_py_of_odd_cop {p1 q2 da db a_v b_v a_full b_full : ℤ} {g : ℕ}
    (hp1_odd : p1 % 2 = 1) (ha_odd : a_v % 2 = 1)
    (he_a : (da * a_full ^ 4) ^ 2 = (p1 * a_v ^ 4) ^ 2 * (g : ℤ))
    (he_b : (db * b_full ^ 4) ^ 2 = (2 * q2 * b_v ^ 4) ^ 2 * (g : ℤ))
    (hodd_cop : ∀ q : ℕ, q.Prime → q ≠ 2 → ¬ ((q : ℤ) ∣ da * a_full ^ 4 ∧ (q : ℤ) ∣ db * b_full ^ 4)) :
    IsCoprime (p1 * a_v ^ 4) (2 * q2 * b_v ^ 4) := by
  rw [Int.isCoprime_iff_nat_coprime]
  by_contra hnc
  obtain ⟨q, hq, hq1, hq2⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnc
  have d_a : (q : ℤ) ∣ p1 * a_v ^ 4 := Int.natCast_dvd.mpr hq1
  have d_b : (q : ℤ) ∣ 2 * q2 * b_v ^ 4 := Int.natCast_dvd.mpr hq2
  have hq2_ne : q ≠ 2 := by
    rintro rfl
    have ha4 : a_v ^ 4 % 2 = 1 := by
      obtain ⟨k, hk⟩ : ∃ k, a_v = 2 * k + 1 := ⟨a_v / 2, by omega⟩
      rw [hk]
      have : (2 * k + 1) ^ 4 = 2 * (8 * k ^ 4 + 16 * k ^ 3 + 12 * k ^ 2 + 4 * k) + 1 := by ring
      omega
    have hp1a : (p1 * a_v ^ 4) % 2 = 1 := by rw [Int.mul_emod, hp1_odd, ha4]; decide
    obtain ⟨t, ht⟩ := d_a; omega
  have hqz : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq
  exact hodd_cop q hq hq2_ne
    ⟨hqz.dvd_of_dvd_pow (dvd_trans (dvd_pow d_a (by decide : 2 ≠ 0)) ⟨(g : ℤ), he_a⟩),
     hqz.dvd_of_dvd_pow (dvd_trans (dvd_pow d_b (by decide : 2 ≠ 0)) ⟨(g : ℤ), he_b⟩)⟩

/-- Parameterized coprimality lift `IsCoprime r (q2 * s)` for `close_pythagorean_mod16`. -/
theorem coprime_rq2_of_py {p1 q2 a_v b_v r s : ℤ}
    (hcop_py : IsCoprime (p1 * a_v ^ 4) (2 * q2 * b_v ^ 4))
    (hcop_rs : IsCoprime r s)
    (hdiff : p1 * a_v ^ 4 = (r ^ 4) ^ 2 - (q2 * s ^ 4) ^ 2) :
    IsCoprime r (q2 * s) := by
  have hcop_rq : IsCoprime r q2 := by
    rw [Int.isCoprime_iff_nat_coprime]; by_contra hnc
    obtain ⟨t, ht, htr, htq⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnc
    have htz : Prime (t : ℤ) := Nat.prime_iff_prime_int.mp ht
    have dt_r : (t : ℤ) ∣ r := Int.natCast_dvd.mpr htr
    have dt_q : (t : ℤ) ∣ q2 := Int.natCast_dvd.mpr htq
    have dt_lhs : (t : ℤ) ∣ p1 * a_v ^ 4 := by
      rw [hdiff]
      exact dvd_sub (dvd_pow (dvd_pow dt_r (by decide : 4 ≠ 0)) (by decide : 2 ≠ 0))
        (dvd_pow (dvd_mul_of_dvd_left dt_q _) (by decide : 2 ≠ 0))
    have dt_rhs : (t : ℤ) ∣ 2 * q2 * b_v ^ 4 := dvd_mul_of_dvd_left (dvd_mul_of_dvd_right dt_q 2) _
    exact htz.not_isUnit (hcop_py.isUnit_of_dvd' dt_lhs dt_rhs)
  exact hcop_rq.mul_right hcop_rs

end Adynatos.Descent2
