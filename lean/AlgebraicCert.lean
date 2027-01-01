import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/- Kernel-checked certificates for algebraic and integer-linear infeasibility:
   Farkas dual combinations, Chvatal-Gomory rounding cuts, Hilbert Nullstellensatz
   identities, weighted sum-of-squares (Positivstellensatz) refutations, exact
   quadratic bounding boxes, and kernel-checked divisor enumeration. -/
namespace Adynatos.AlgebraicCert

/-- A nonnegative quantity cannot equal a strictly negative constant. -/
theorem nonneg_unsat {S c : ℤ} (hS : 0 ≤ S) (hc : 0 < c) (heq : S = -c) : False := by
  omega

/-- A nonzero integer constant cannot vanish (Nullstellensatz leaf). -/
theorem nullstellensatz_unsat {c : ℤ} (hc : c ≠ 0) (heq : c = 0) : False :=
  hc heq

/-- Chvatal-Gomory rounding cut for `0 ≤ m * L + c` with `m > 0`:
    since `Int.ediv` is floor division for positive divisors, `0 ≤ L + c / m`. -/
theorem cg_nonneg {m L c : ℤ} (hm : 0 < m) (h : 0 ≤ m * L + c) : 0 ≤ L + c / m := by
  have h1 : -L * m ≤ c := by linarith
  have h2 : -L ≤ c / m := (Int.le_ediv_iff_mul_le hm).mpr h1
  linarith

/-- Boyer-Moore Chvatal-Gomory cut with precomputed floor quotient `q` (`c < m * (q + 1)`):
    discharges `0 ≤ L + q` directly without `Int.ediv` or extra `norm_num` steps. -/
theorem cg_nonneg_q {m L c q : ℤ} (hm : 0 < m) (hq : c < m * (q + 1))
    (h : 0 ≤ m * L + c) : 0 ≤ L + q := by
  by_contra! hlt
  have hle : L + q + 1 ≤ 0 := by omega
  nlinarith

/-- Chvatal-Gomory upper-bound form: `m * L ≤ b` with `m > 0` implies `L ≤ b / m`. -/
theorem cg_round {m L b : ℤ} (hm : 0 < m) (h : m * L ≤ b) : L ≤ b / m :=
  (Int.le_ediv_iff_mul_le hm).mpr (by linarith)

/-- Exact SOS bounding box: `u^2 + S = M` with `S ≥ 0` and `M < (B + 1)^2` forces `|u| ≤ B`. -/
theorem sos_bound {u S M B : ℤ} (hS : 0 ≤ S) (hB : 0 ≤ B)
    (hhi : M < (B + 1) ^ 2) (heq : u ^ 2 + S = M) : -B ≤ u ∧ u ≤ B := by
  have hsq : u ^ 2 < (B + 1) ^ 2 := by linarith
  constructor <;> by_contra! h <;> nlinarith

/-- Integer branch-and-bound split at a cut `k`. -/
theorem split_le_ge (u k : ℤ) : 0 ≤ k - u ∨ 0 ≤ u - (k + 1) := by
  omega

/-- Integer trichotomy into zero, positive, and negative branches. -/
theorem split_sign (u : ℤ) : u = 0 ∨ 0 ≤ u - 1 ∨ 0 ≤ -u - 1 := by
  omega

/-- Zero-allocation pure-`ℕ` countdown checking every positive divisor `1 ≤ d ≤ k` of `C`
    has both `+d` and `-d` listed in `ds`. -/
def allDivs (C : ℕ) (ds : List ℤ) : ℕ → Bool
  | 0 => true
  | k + 1 =>
    let d := k + 1
    (if C % d == 0 then ds.contains (d : ℤ) && ds.contains (-(d : ℤ)) else true) &&
      allDivs C ds k

private theorem allDivs_spec {C : ℕ} {ds : List ℤ} :
    ∀ {k : ℕ}, allDivs C ds k = true → ∀ d : ℕ, 0 < d → d ≤ k → C % d = 0 →
      (d : ℤ) ∈ ds ∧ (-(d : ℤ)) ∈ ds
  | 0, _, _, hpos, hle, _ => absurd (Nat.lt_of_lt_of_le hpos hle) (Nat.not_lt_zero _)
  | k + 1, h, d, hpos, hle, hdvd => by
    simp only [allDivs, Bool.and_eq_true] at h
    rcases Nat.lt_or_eq_of_le hle with hlt | rfl
    · exact allDivs_spec h.2 d hpos (Nat.lt_succ_iff.mp hlt) hdvd
    · have h1 := h.1
      rw [beq_iff_eq.mpr hdvd] at h1
      simp only [↓reduceIte, Bool.and_eq_true] at h1
      exact ⟨List.contains_iff_mem.mp h1.1, List.contains_iff_mem.mp h1.2⟩

/-- Kernel-checked divisor enumeration for `t * s = C` (`C ≠ 0`), using a zero-allocation
    pure-`ℕ` `decide +kernel` sweep over `1..|C|` (half the range, zero `List.range` / `Int.emod`). -/
theorem divisors_of_mul_eq {t s C : ℤ} {ds : List ℤ}
    (hC : C ≠ 0) (hmul : t * s = C)
    (hchk : allDivs C.natAbs ds C.natAbs = true) :
    t ∈ ds := by
  have ht0 : t ≠ 0 := by
    intro h; rw [h, zero_mul] at hmul; exact hC hmul.symm
  have hdvd_nat : t.natAbs ∣ C.natAbs := by
    refine ⟨s.natAbs, ?_⟩
    have h := congrArg Int.natAbs hmul
    simpa [Int.natAbs_mul] using h.symm
  have hle : t.natAbs ≤ C.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr hC) hdvd_nat
  have hpos : 0 < t.natAbs := Int.natAbs_pos.mpr ht0
  have hrem : C.natAbs % t.natAbs = 0 := Nat.mod_eq_zero_of_dvd hdvd_nat
  have ⟨hpos_mem, hneg_mem⟩ := allDivs_spec hchk t.natAbs hpos hle hrem
  rcases Int.natAbs_eq t with h | h
  · rw [h]; exact hpos_mem
  · rw [h]; exact hneg_mem

end Adynatos.AlgebraicCert
