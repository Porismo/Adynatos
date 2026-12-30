import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/- Kernel-checked certificates for algebraic and integer-linear infeasibility:
   Farkas dual combinations, Chvatal-Gomory rounding cuts, Hilbert Nullstellensatz
   identities, weighted sum-of-squares (Positivstellensatz) refutations, and
   exact quadratic bounding boxes. -/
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

end Adynatos.AlgebraicCert
