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

/-- Kernel-checked divisor enumeration for `t * s = C` (`C ≠ 0`), replacing
    `interval_cases` with a single reflected `decide +kernel` sweep over `[-|C|, |C|]`. -/
theorem divisors_of_mul_eq {t s C : ℤ} {ds : List ℤ}
    (hC : C ≠ 0) (hmul : t * s = C)
    (hchk : (List.range (2 * C.natAbs + 1)).all (fun i =>
      let d : ℤ := (i : ℤ) - (C.natAbs : ℤ)
      if d == 0 then true else if C % d == 0 then ds.contains d else true) = true) :
    t ∈ ds := by
  have ht0 : t ≠ 0 := by
    intro h; rw [h, zero_mul] at hmul; exact hC hmul.symm
  have hdvd_nat : t.natAbs ∣ C.natAbs := by
    refine ⟨s.natAbs, ?_⟩
    have h := congrArg Int.natAbs hmul
    simpa [Int.natAbs_mul] using h.symm
  have hle : t.natAbs ≤ C.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr hC) hdvd_nat
  have hbd : -(C.natAbs : ℤ) ≤ t ∧ t ≤ (C.natAbs : ℤ) := by
    have h1 : (t.natAbs : ℤ) ≤ (C.natAbs : ℤ) := Int.ofNat_le.mpr hle
    rcases Int.natAbs_eq t with h | h <;> omega
  let idx : ℕ := (t + (C.natAbs : ℤ)).toNat
  have hidx_lt : idx < 2 * C.natAbs + 1 := by omega
  have hidx_mem : idx ∈ List.range (2 * C.natAbs + 1) := List.mem_range.mpr hidx_lt
  have hidx_val : (idx : ℤ) - (C.natAbs : ℤ) = t := by omega
  have hinst := List.all_eq_true.mp hchk idx hidx_mem
  dsimp only at hinst
  rw [hidx_val] at hinst
  have ht_beq : (t == 0) = false := beq_false_of_ne ht0
  have hrem : C % t = 0 := Int.emod_eq_zero_of_dvd ⟨s, by rw [← hmul]⟩
  have hrem_beq : (C % t == 0) = true := beq_iff_eq.mpr hrem
  rw [ht_beq, hrem_beq] at hinst
  simp only [Bool.false_eq_true, ↓reduceIte] at hinst
  exact List.contains_iff_mem.mp hinst

end Adynatos.AlgebraicCert
