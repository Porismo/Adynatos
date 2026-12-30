# Adynatos Performance Rubric

A reusable engineering standard governing every discovery engine, kernel checker, and Lean emitter in Adynatos. Every principle preserves the hard soundness invariant — **zero `sorry`, zero custom axioms, zero `native_decide`/`unsafe`, strictly `['propext', 'Classical.choice', 'Quot.sound']` verified by both Lean and Nanoda** — while pushing Python search, Lean elaboration, kernel reduction, and Nanoda export to the speed and conciseness of the original hand-tuned engines and beyond.

[README](../README.md) · [Documentation](README.md) · [Guide](guide.md) · [Reference](reference.md) · [Performance Rubric](performance-rubric.md)

---

## The Eight Principles

### P1. Full Decomposition & Factorization (*"Everything Fully Decomposed"*)

Never run a global search, Gram matrix, or tactic script over an object that factors into smaller independent parts.

- **Classical foundations:**
  - W. S. Brown (1971), *"On Euclid's Algorithm and the Computation of Polynomial Greatest Common Divisors"*, J. ACM 18(4):478–504 — primitive part and integer content separation.
  - D. Y. Y. Yun (1976), *"On Square-Free Decomposition Algorithms"*, Proc. SYMSAC '76, pp. 26–35 — square-free polynomial factorization.
  - R. E. Tarjan (1972), *"Depth-First Search and Linear Graph Algorithms"*, SIAM J. Comput. 1(2):146–160 — linear-time connected-component and block decomposition.
  - U. Bertelé & F. Brioschi (1972), *Nonserial Dynamic Programming*, Academic Press — constraint-graph elimination ordering by variable degree.
  - E. Kaltofen (1985), *"Computing with Polynomials Given by Straight-Line Programs I"*, Proc. STOC '85 — preserving factored / straight-line representations instead of expanding.
- **Required pattern across Adynatos:**
  - Partition multi-constraint systems into variable-disjoint connected components (`poly.connected_components`) and solve the smallest component first, emitting **only** that component's hypotheses (`engine/compose.py`).
  - Block-diagonalize Gram matrices over disjoint variable groups (`engine/algebraic_cert.py:sos_decompose_poly`), reducing $O((\sum n_i)^3)$ LDL^T factorization to $O(\sum n_i^3)$ and unlocking higher-arity block-separable quartics.
  - Extract primitive content (`poly.primitive`) and hoist shared prime-valuation / positivity proofs once per branch instead of duplicating them across proof leaves (`engine/descent2.py`).

---

### P2. Canonical Quotienting & Symmetry Collapse

Equivalent algebraic states and symmetric proof branches must be normalized to a single canonical representative and checked at most once.

- **Classical foundations:**
  - B. F. Caviness (1970), *"On Canonical Forms and Simplification"*, J. ACM 17(2):385–396.
  - J. Moses (1971), *"Algebraic Simplification: A Guide for the Perplexed"*, Comm. ACM 14(8):527–537.
  - E. Goto (1974), *"Monocopy and Associative Algorithms in an Extended Lisp"*, Technical Report 74-03, University of Tokyo — hash-consing and canonical DAG sharing.
- **Required pattern across Adynatos:**
  - Normalize polynomials to primitive, sign-canonical form (`poly.canonical`) and memoize canonical constraint states in AND/OR search (`engine/compose.py:solve_context`).
  - Collapse exact involutions in the Lean library rather than emitting mirrored proof trees — e.g. `Adynatos.Descent2.close_both_odd_symm` collapses the `(d1, u) ↔ (d2, v)` symmetry of `A*(x^4 - y^4) = B*z^4`, halving the both-odd branch.
  - Quotient out search symmetries before candidate enumeration (`quadratic_identity.search_key` under `x ↦ -x`; `compose.shape` under sign negation).

---

### P3. Cheap-Before-Expensive Witness & Modular Screening

Never spend seconds searching for an impossibility proof on a solvable control. Reject satisfiable instances in microseconds via small-box witness screening, modular sieves, and fail-first variable ordering.

- **Classical foundations:**
  - D. H. Lehmer (1966), *"The Machine Tools of Combinatorics"* / *DLS-127 Delay-Line Sieve* — fast modular screening before deep search.
  - S. Cabay (1971), *"Exact Solution of Linear Equations"*, Proc. SYMSAC '71, and J. D. Dixon (1982), *"Exact Solution of Linear Equations Using p-adic Expansions"*, Numer. Math. 40:137–141 — modular and $p$-adic screening prior to exact global arithmetic.
  - R. A. DeMillo & R. J. Lipton (1978), R. Zippel (1979), J. T. Schwartz (1980) — low-cost polynomial evaluation screening.
  - R. M. Haralick & G. L. Elliott (1980), *"Increasing Tree Search Efficiency for Constraint Satisfaction Problems"*, Artificial Intelligence 14(3):263–313 — forward checking and fail-first (minimum remaining values) ordering.
- **Required pattern across Adynatos:**
  - Run a `< 0.1 ms` small-solution witness screen before every expensive search (`quadratic_identity._has_small_cubic_point` / `_has_small_quad_point`, `descent2._has_small_quartic_sol`, `poly.has_small_witness` in `algebraic_cert.discover` and every DFS node of `compose.solve_context`).
  - **Soundness guard for sublattice wrappers:** never run an unconstrained integer witness screen on a `Given` image curve (`compose.pulled`), whose integer points may lie outside the pulled-back sublattice.
  - Derive RUP hints directly from the 1-UIP conflict implication graph in $O(\text{width})$ time rather than rescanning the clause database on every conflict (`engine/lrat.py`).

---

### P4. Reflected Parameterized Checkers Over Tactic Scripts

Move repeated algebraic/combinatorial proof structure into a single kernel-verified theorem in `lean/*.lean`, and instantiate it with compact data + `decide +kernel` rather than emitting hundreds of lines of tactics.

- **Classical foundations:**
  - R. S. Boyer & J. S. Moore (1981), *"Metafunctions: Proving Them Correct and Using Them Efficiently as New Proof Procedures"*, in *The Correctness Problem in Computer Science*, Academic Press, pp. 103–184.
  - G. E. Collins & A. G. Akritas (1976), *"Polynomial Real Root Isolation Using Descartes' Rule of Signs"*, Proc. SYMSAC '76, pp. 272–275.
  - G. T. Cargo & O. Shisha (1966), *"The Bernstein Form of a Polynomial"*, J. Res. NBS 70B:79–81.
- **Required pattern across Adynatos:**
  - **Kernel-efficient data structures:** `decide +kernel` runs Lean's WHNF kernel reducer (where `Array` reduces via `List`). Use structurally recursive binary radix tries (`Adynatos.Lrat.Trie`) for $O(\log n)$ kernel-reduced clause lookup and assumption checking without `WellFounded.fix` overhead.
  - **Boyer–Moore clause and congruence checkers:**
    - `Adynatos.Lrat`: `evalClause_pos_eq`, `evalClause_amo`, `evalClause_neg_1/2/3/cons` (1 line per clause, linear in arity).
    - `Adynatos.Descent2`: `not_pow4_dvd_of_check`, `powListProd` + `eq_of_powListProd`, `prim_mod_of_odd_cop`, `coprime_sg_of_odd_cop`, `coprime_py_of_odd_cop`, `coprime_rq2_of_py`.
    - `Adynatos.AlgebraicCert`: `cg_nonneg_q` (direct integer floor-cut check without `Int.ediv`), `divisors_of_mul_eq` (single `decide +kernel` divisor sweep replacing `interval_cases`).
    - `Adynatos.QuarticReciprocity.mod8_lift` and `Adynatos.Reciprocity.mod9_mod2_lift` (compressing emitted reciprocity proofs to 12–14 lines).

---

### P5. Minimal Core Extraction & Dead-Step Pruning

Never emit a clause, cut, hypothesis, atom, or derived inequality that does not contribute to the final contradiction.

- **Classical foundations:**
  - L. Wos, R. Overbeek, E. Lusk & J. Boyle (1965–1976) — subsumption and demodulation in resolution theorem proving.
  - D. A. Kohler (1967), *"Projections of Convex Polyhedral Sets"*, ORC Report 67-29, UC Berkeley — redundancy-free polyhedral projection.
  - A. K. Mackworth (1977), *"Consistency in Networks of Relations"*, Artificial Intelligence 8(1):99–118 (AC-3) and E. C. Freuder (1978, 1982) — preprocessing and backtrack-free constraint pruning.
- **Required pattern across Adynatos:**
  - **LRAT core trimming:** apply unary-first subsumption before solving, prune unreferenced learned clauses and unnecessary `del` steps (`lrat.prune_lrat_steps`), and for bounded-integer encodings extract the exact UNSAT clause core and compact SAT atom IDs (`lrat.extract_unsat_core`, `lrat._compact_atoms`).
  - **ILP/SOS backward support tracing:** trace used inequalities and equations backwards from Farkas leaves (`algebraic_cert._prune_ilp_tree`), dropping dead Chvátal–Gomory cuts, unused original constraints, and unused quadratic-SOS linear consequences.
  - **AND/OR zero-copy hypothesis transport:** in `compose.py`, reuse parent hypothesis handles directly whenever a constraint does not mention the substituted variable.

---

### P6. Fraction-Free & Swell-Controlled Exact Arithmetic

Keep exact integer and rational intermediates primitive, single-pass, and free of avoidable coefficient swell or redundant S-polynomials.

- **Classical foundations:**
  - E. H. Bareiss (1968), *"Sylvester's Identity and Multistep Integer-Preserving Gaussian Elimination"*, Math. Comp. 22(103):565–578.
  - G. H. Bradley (1971), G. Havas & L. S. Sterling (1979), P. D. Domich, R. Kannan & L. E. Trotter (1987) — swell-controlled integer normal forms.
  - R. Gebauer & H. M. Möller (1988), *"On an Installation of Buchberger's Algorithm"*, J. Symbolic Computation 6(2–3):275–286 — Product & Chain Criteria with degree-ordered priority queues.
- **Required pattern across Adynatos:**
  - Use a `heapq` degree-ordered pair queue with both the Gebauer–Möller Product Criterion and Chain Criterion in `algebraic_cert.prove_nullstellensatz`.
  - Use single-pass Schur complement elimination in `algebraic_cert.sos_bounds` (no dead matrix allocations or redundant re-elimination).
  - Divide out integer GCD content from Farkas multipliers, SOS weights, and Nullstellensatz cofactors; use plain `dict` polynomial arithmetic and memoized power tables in `engine/poly.py`.

---

### P7. Explicit-Context, Zero-Search Tactic Hygiene

Emitted Lean proofs must be deterministic proof terms or explicit-context tactic invocations with zero uncontrolled context search.

- **Classical foundation:**
  - G. Nelson & D. C. Oppen (1979), *"Simplification by Cooperating Decision Procedures"*, ACM TOPLAS 1(2):245–257 — clean separation between directed decision steps and global search.
- **Hard rules (enforced automatically by `tests/test_performance_rubric.py`):**
  1. **Zero `simp_all`** in any emitted proof.
  2. **Zero bare `simp`**, **zero unconstrained `linarith` / `nlinarith`** — always `simp only [...]`, `linarith only [...]`, `nlinarith only [...]`.
  3. **Zero `interval_cases`** over wide numeric ranges — use reflected `decide +kernel` checkers (`divisors_of_mul_eq`, `not_pow4_dvd_of_check`).
  4. **Zero elaborator `decide`** on large moduli or tables — always `decide +kernel`.
  5. **Prefer `linear_combination`** over `ring` when deriving identities from hypotheses.

---

### P8. Minimal Dependency Closure & Modular Compilation

Import only the exact Mathlib and local Lean modules required by the theorems actually used, compile every static module at most once per content hash, and never write `.olean` files for leaf queries.

- **Classical foundation:**
  - C. M. Fiduccia (1972), *"Polynomial Evaluation via the Division Algorithm"*, Proc. STOC '72 — amortizing shared subcomputations across modular boundaries.
- **Required pattern across Adynatos:**
  - Content-addressed `.olean` caching for **all** static `lean/*.lean` step modules (`theorems.prepare_step_module`, respecting `ADYNATOS_CACHE_DIR` and `ADYNATOS_NO_CACHE`).
  - Leaf-only checking (`compile_leaf`, omitting `-o`) for `Equations.lean` and `Requests.lean`, and single-compile reuse of `Claims.olean` (`leanpipe.replay(..., precompiled_claims=...)`).
  - Split independent heavy libraries: `lean/QuarticReciprocity.lean` has zero dependency on `CubeSymbol`, `SplitNorm`, or `QuadraticIdentity`; `lean/AlgebraicCert.lean` drops `ZMod` and `IntervalCases`; `lean/Descent2.lean` drops `FLT.Four`; `compose.py:mod_eq` uses already-cached `Adynatos.Residues.rejectShared`.

---

## Quantitative Budgets & Measured Benchmarks

All quantitative budgets below are automatically checked by `tests/test_performance_rubric.py`:

| Metric | Before Rubric | Target Budget | After Rubric |
|---|---:|---:|---:|
| `quadratic_identity` on `control_zero` (`y^3 = x^6 + 2x + 27`) | ~434,000 ms | < 10 ms | **0.06 ms** (`7.6M×`) |
| `quadratic_identity` on `t75_r4c1_ctrl` | 5,930 ms | < 10 ms | **0.05 ms** (`112,000×`) |
| `descent2` on `quartic_ctrl_15` / `quartic_ctrl_5` | ~2 ms | < 1 ms | **0.003 ms** |
| `algebraic_cert.discover` on `quartic_ctrl_15` | 2.17 ms | < 1 ms | **0.05 ms** (`44×`) |
| `descent2` 5 live quartics total (lines / `norm_num`) | 3,745 / 1,974 | < 650 / < 300 | **636 / 253** (`5.9×` / `7.8×`) |
| `lrat` `int_k4` bounded-int proof (lines / `simp_all` / `by_cases`) | 164 / 30 / 60 | < 90 / 0 / 0 | **78 / 0 / 0** (22 of 34 clauses) |
| `lrat` `x^2 + y^2 = 15` proof (lines / `simp_all` / `by_cases`) | 415 / 91 / 182 | < 180 / 0 / 0 | **154 / 0 / 0** (51 of 93 clauses) |
| `reciprocity` quartic / cubic proof size (lines) | 45–55 | ≤ 22 | **12 / 14** |
| `algebraic_cert` diamond ILP + decoys (bare `linarith` / decoy cuts) | 5 / kept | 0 / pruned | **0 / pruned** |
| Soundness audit (`leanpipe.untrusted`, axioms) | 0 / 3 std | 0 / 3 std | **0 / 3 std** |
