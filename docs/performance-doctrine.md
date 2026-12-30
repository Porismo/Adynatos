# Adynatos Performance Doctrine

The standing engineering doctrine governing every discovery engine, Lean certificate checker, proof emitter, and search pipeline in Adynatos. All contributors and coding agents (see [`AGENTS.md`](../AGENTS.md)) must follow these principles whenever adding, modifying, or reviewing code in `engine/`, `lean/`, `theorems.py`, or `tests/`.

[README](../README.md) · [Documentation](README.md) · [Guide](guide.md) · [Reference](reference.md) · [Performance Doctrine](performance-doctrine.md)

---

## Law 0 — Non-Negotiable Soundness Invariant

Performance never overrides soundness. Every optimization must preserve Adynatos's dual-kernel trust boundary:

- **Zero `sorry`**, **zero custom `axiom`**, **zero `native_decide` / `decide +native` / `unsafe` / `implemented_by`** anywhere in `lean/*.lean` or emitted proofs (`leanpipe.untrusted(src, '')` must be `None`).
- **Standard axioms only:** every exported theorem must depend strictly on a subset of `['propext', 'Classical.choice', 'Quot.sound']`, checked by both Lean 4 and [Nanoda](https://github.com/ammkrn/nanoda_lib).
- **Zero-trust search:** Python (`engine/`) may use arbitrary heuristics, pruning, and witness screens because Lean + Nanoda independently verify every emitted certificate — **provided** no screen ever rejects a valid proof path unsoundly (e.g. never apply an unconstrained integer witness screen to a sublattice-restricted `Given` curve).
- **Rebuild binding:** `recheck.py --rebuild` must reproduce the exported proof from saved `.lean` sources byte for byte. Any `.olean` caching must still copy every `.lean` source into the published output directory and respect `ADYNATOS_CACHE_DIR` and `ADYNATOS_NO_CACHE=1`.

---

## The Eight Doctrinal Principles

### P1. Full Decomposition & Factorization (*"Everything Fully Decomposed"*)

**Mandate:** Never run a global search, matrix factorization, or tactic script over an object that decomposes into smaller independent factors, variable blocks, or connected components.

- **Classical foundations:**
  - W. S. Brown (1971), *"On Euclid's Algorithm and the Computation of Polynomial Greatest Common Divisors"*, J. ACM 18(4):478–504 — primitive part and integer content separation.
  - D. Y. Y. Yun (1976), *"On Square-Free Decomposition Algorithms"*, Proc. SYMSAC '76, pp. 26–35 — square-free polynomial decomposition.
  - R. E. Tarjan (1972), *"Depth-First Search and Linear Graph Algorithms"*, SIAM J. Comput. 1(2):146–160 — linear-time connected-component and block decomposition.
  - U. Bertelé & F. Brioschi (1972), *Nonserial Dynamic Programming*, Academic Press — constraint-hypergraph variable elimination ordering.
  - E. Kaltofen (1985), *"Computing with Polynomials Given by Straight-Line Programs I"*, Proc. STOC '85 — preserving factored / straight-line structure instead of expanding.
- **Anti-patterns vs. required patterns:**
  - *Avoid:* Solving a decoupled 6-variable system monolithically, building one dense Gram matrix over variable-disjoint sums, or re-elaborating shared prime valuations inside every branch leaf.
  - *Require:* Partition multi-constraint systems via `poly.connected_components` and solve the smallest independent component first, emitting **only** that component's hypotheses (`engine/compose.py`); block-diagonalize disjoint variable groups in `sos_decompose_poly` so $O((\sum n_i)^3)$ drops to $O(\sum n_i^3)$ (`engine/algebraic_cert.py`); extract primitive content (`poly.primitive`) and hoist shared prime-valuation / positivity proofs once per branch (`engine/descent2.py`).

---

### P2. Canonical Quotienting & Symmetry Collapse

**Mandate:** Normalize algebraically equivalent states to one canonical representative, deduplicate visited search states, and collapse exact involutions in the Lean library instead of emitting mirrored proofs.

- **Classical foundations:**
  - B. F. Caviness (1970), *"On Canonical Forms and Simplification"*, J. ACM 17(2):385–396.
  - J. Moses (1971), *"Algebraic Simplification: A Guide for the Perplexed"*, Comm. ACM 14(8):527–537.
  - E. Goto (1974), *"Monocopy and Associative Algorithms in an Extended Lisp"*, Technical Report 74-03, University of Tokyo — hash-consing and canonical DAG sharing.
- **Anti-patterns vs. required patterns:**
  - *Avoid:* Emitting duplicated proof subtrees for symmetric variable swaps, or re-exploring equivalent constraint sets reached along different transform paths.
  - *Require:* Normalize polynomials to primitive, sign-canonical form (`poly.canonical`) and memoize canonical failed states by depth (`engine/compose.py`); quotient symmetries inside Lean lemmas (`Adynatos.Descent2.close_both_odd_symm` collapses `(d1, u) ↔ (d2, v)`); canonicalize candidate search keys (`quadratic_identity.search_key` under `x ↦ -x`, `compose.shape` under negation).

---

### P3. Cheap-Before-Expensive Witness & Modular Screening

**Mandate:** Reject satisfiable controls and dead branches in microseconds before invoking deep search, factorization, simplex, Buchberger, or CDCL; derive proof hints directly from solver state instead of rescanning databases.

- **Classical foundations:**
  - D. H. Lehmer (1966), *"The Machine Tools of Combinatorics"* / *DLS-127 Delay-Line Sieve* — fast modular screening before deep search.
  - S. Cabay (1971), *"Exact Solution of Linear Equations"*, Proc. SYMSAC '71, and J. D. Dixon (1982), *"Exact Solution of Linear Equations Using p-adic Expansions"*, Numer. Math. 40:137–141 — modular / $p$-adic fast paths before exact global arithmetic.
  - R. A. DeMillo & R. J. Lipton (1978), R. Zippel (1979), J. T. Schwartz (1980) — rapid evaluation screening for polynomial witnesses.
  - R. M. Haralick & G. L. Elliott (1980), *"Increasing Tree Search Efficiency for Constraint Satisfaction Problems"*, Artificial Intelligence 14(3):263–313 — forward checking and fail-first (minimum remaining values) variable ordering.
- **Anti-patterns vs. required patterns:**
  - *Avoid:* Running 441,992 identity candidates on a curve with a trivial point `(0, 3)`, exploring 48 AND/OR nodes on a satisfiable control, or rescanning the entire SAT clause DB on every CDCL conflict ($O(\text{conflicts} \cdot |db|)$).
  - *Require:* Guard every expensive engine with a `< 0.1 ms` witness screen (`_has_small_cubic_point` / `_has_small_quad_point` in `quadratic_identity.py` — **skipped on `Given` sublattice wrappers!** — `_has_small_quartic_sol` in `descent2.py`, `poly.has_small_witness` in `algebraic_cert.discover` and every DFS node of `andor.solve_context`, and complete-parse `all_read` witness short-circuiting in `theorems.py` before invoking `#probe`); order split variables fail-first; record 1-UIP RUP hints directly from the CDCL conflict graph in $O(\text{width})$ time (`engine/sat_cdcl.py`).

---

### P4. Reflected Parameterized Checkers Over Tactic Scripts

**Mandate:** Whenever emitted proofs repeat structured arithmetic, congruence lifting, clause verification, or finite enumeration, factor the logic into a kernel-checked parameterized theorem in `lean/*.lean` and instantiate it with compact data + `decide +kernel`.

- **Classical foundations:**
  - R. S. Boyer & J. S. Moore (1981), *"Metafunctions: Proving Them Correct and Using Them Efficiently as New Proof Procedures"*, in *The Correctness Problem in Computer Science*, Academic Press, pp. 103–184.
  - G. E. Collins & A. G. Akritas (1976), *"Polynomial Real Root Isolation Using Descartes' Rule of Signs"*, Proc. SYMSAC '76, pp. 272–275.
  - G. T. Cargo & O. Shisha (1966), *"The Bernstein Form of a Polynomial"*, J. Res. NBS 70B:79–81.
- **Anti-patterns vs. required patterns:**
  - *Avoid:* Emitting hundreds of lines of per-clause `by_cases ... <;> simp_all`, wide `interval_cases` splits, repeated `ZMod` lifting boilerplate, or `List` linear scans / `WellFounded.fix` inside `decide +kernel` checkers (note: in Lean 4's kernel WHNF reducer, `Array` reduces via `List`).
  - *Require:* Structurally recursive binary radix tries (`Adynatos.Lrat.Trie`) for $O(\log n)$ kernel-reduced lookup without `Acc.rec` overhead; pre-compiled pure-`ℕ` polynomial ASTs (`NatForm` + `compileNat` + `evalNat1`/`evalNat2`), zero-allocation `allNat` countdown loops, pure-`ℕ` binary `powMod` + `splitNat`, and boolean XOR Hilbert symbols in `QuadraticIdentity.lean` and `LinkedIdentity.lean` (in Lean 4's C++ kernel, `Nat` arithmetic hits native GMP primitives whereas `Int` unfolds sign-dispatch definitions at every node); linear-arity Boyer–Moore checkers (`Lrat.evalClause_pos_eq`, `evalClause_amo`, `evalClause_neg_1/2/3/cons`; `Descent2.not_pow4_dvd_of_check`, `powListProd`/`eq_of_powListProd`, `prim_mod_of_odd_cop`, coprimality helpers; `AlgebraicCert.cg_nonneg_q`, `divisors_of_mul_eq`; `QuarticReciprocity.mod8_lift`, `Reciprocity.mod9_mod2_lift`).

---

### P5. Minimal Core Extraction & Dead-Step Pruning

**Mandate:** Never emit a clause, cut, SAT atom, hypothesis, or intermediate derivation that does not contribute to the final contradiction.

- **Classical foundations:**
  - L. Wos, R. Overbeek, E. Lusk & J. Boyle (1965–1976) — subsumption and demodulation in resolution theorem proving.
  - D. A. Kohler (1967), *"Projections of Convex Polyhedral Sets"*, ORC Report 67-29, UC Berkeley — redundancy-free polyhedral projection.
  - A. K. Mackworth (1977), *"Consistency in Networks of Relations"*, Artificial Intelligence 8(1):99–118 (AC-3) and E. C. Freuder (1978, 1982) — consistency preprocessing and backtrack-free pruning.
- **Anti-patterns vs. required patterns:**
  - *Avoid:* Emitting all generated CNF clauses or unused learned LRAT steps, keeping dead Chvátal–Gomory cuts or unused quadratic-SOS consequences, or re-proving `h0 : g = g := by ring` for untouched hypotheses across AND/OR splits.
  - *Require:* Unary-first Wos–Overbeek subsumption before CDCL, `lrat.prune_lrat_steps` (drops dead learned steps and unneeded `del` steps), and `lrat.extract_unsat_core` + `_compact_atoms` for bounded-int proofs; backward support tracing (`algebraic_cert._prune_ilp_tree`) dropping dead CG cuts, unused original constraints, and unused `sos_ilp` derivations; zero-copy hypothesis handle reuse in `compose.py:transport_hyps_safe`.

---

### P6. Fraction-Free & Swell-Controlled Exact Arithmetic

**Mandate:** Prevent intermediate expression swell, eliminate redundant S-polynomial reductions, and avoid dead allocations or duplicate passes in exact arithmetic.

- **Classical foundations:**
  - E. H. Bareiss (1968), *"Sylvester's Identity and Multistep Integer-Preserving Gaussian Elimination"*, Math. Comp. 22(103):565–578.
  - G. H. Bradley (1971), G. Havas & L. S. Sterling (1979), P. D. Domich, R. Kannan & L. E. Trotter (1987) — swell-controlled integer normal forms.
  - R. Gebauer & H. M. Möller (1988), *"On an Installation of Buchberger's Algorithm"*, J. Symbolic Computation 6(2–3):275–286 — Product & Chain Criteria with degree-ordered pair queues.
- **Anti-patterns vs. required patterns:**
  - *Avoid:* Re-sorting the Buchberger pair list every iteration without the Chain Criterion, allocating/eliminating discarded Gram matrices, using `collections.Counter` in hot polynomial inner loops, or leaving unreduced common factors in certificate multipliers.
  - *Require:* `heapq` degree-ordered pair queues with Gebauer–Möller Product & Chain Criteria (`algebraic_cert.prove_nullstellensatz`); single-pass Schur complement elimination (`algebraic_cert.sos_bounds`); integer GCD content division on Farkas multipliers, SOS weights, and Nullstellensatz cofactors; plain `dict` polynomial arithmetic and memoized power tables (`engine/poly.py`).

---

### P7. Explicit-Context, Zero-Search Tactic Hygiene

**Mandate:** Emitted Lean proofs must be deterministic proof terms or explicit-context tactic invocations — never uncontrolled context search.

- **Classical foundation:**
  - G. Nelson & D. C. Oppen (1979), *"Simplification by Cooperating Decision Procedures"*, ACM TOPLAS 1(2):245–257 — separating directed theory steps from global search.
- **Hard syntactic rules (enforced automatically by `tests/test_performance_doctrine.py`):**
  1. **Zero `simp_all`** in any emitted proof.
  2. **Zero bare `simp`**, **zero unconstrained `linarith` or `nlinarith`** — always write `simp only [...]`, `linarith only [...]`, `nlinarith only [...]`.
  3. **Zero `interval_cases`** over wide numeric ranges — use reflected `decide +kernel` checkers (`divisors_of_mul_eq`, `not_pow4_dvd_of_check`).
  4. **Zero elaborator `decide`** on large moduli or tables — always use `decide +kernel`.
  5. **Prefer `linear_combination`** over `ring` when proving polynomial identities from hypotheses.

---

### P8. Minimal Dependency Closure & Modular Compilation

**Mandate:** Import only the exact Mathlib and local Lean modules needed by the theorems actually used, compile every static Lean module at most once per content hash, and never write `.olean` files for leaf queries.

- **Classical foundation:**
  - C. M. Fiduccia (1972), *"Polynomial Evaluation via the Division Algorithm"*, Proc. STOC '72 — amortizing shared subcomputations across modular boundaries.
- **Anti-patterns vs. required patterns:**
  - *Avoid:* Bundling unrelated heavy number-theory libraries together (e.g. pulling `CubeSymbol` + `SplitNorm` + `QuadraticIdentity` into quartic reciprocity), importing `ZMod` or `IntervalCases` into arithmetic certificate modules, recompiling static `lean/*.lean` modules on every search, writing `.olean` files for `Equations.lean` / `Requests.lean`, or compiling `Claims.lean` twice when `lean_terms` succeeds.
  - *Require:* Content-addressed `.olean` caching for all static step modules (`theorems.prepare_step_module`), leaf-only checking (`compile_leaf`), single-compile `Claims.olean` reuse (`precompiled_claims`), minimal per-variant module routing in `theorems._steps_modules` (e.g. standalone `QuarticReciprocity.lean`), and reuse of already-cached `Adynatos.Residues.rejectShared` for modular contradictions.

---

## Mandatory Pre-PR Doctrine Checklist

Before merging any change to an engine, Lean module, or emitter:

1. **Soundness:** `leanpipe.untrusted` returns `None` on every `lean/*.lean`; all live Lean + Nanoda tests pass with only `['propext', 'Classical.choice', 'Quot.sound']`.
2. **Paired controls:** Every new proof method or rule has both positive cases and nearby solvable controls, and solvable controls reject in `< 100 ms` (target `< 1 ms`).
3. **Proof size & tactic hygiene:** Emitted proofs have **0 `simp_all`**, **0 bare `linarith`/`nlinarith`**, **0 `interval_cases`**, and fit tight line/tactic budgets enforced in `tests/test_performance_doctrine.py`.
4. **Minimal imports:** Inspect every `import` line in touched `lean/*.lean` files and `theorems._steps_modules`; remove any transitive or unused import.
5. **Automated gates:** Run `python3 -BS -m unittest -v tests.test_performance_doctrine`, all affected live Lean + Nanoda test modules, `lake build`, and `lake env python3 -BS .github/scripts/replay_exports.py`.

---

## Quantitative Budgets & Measured Proof-of-Standard Benchmarks

All budgets below are enforced continuously by [`tests/test_performance_doctrine.py`](../tests/test_performance_doctrine.py).

### Local Search & Emitted Proof Compression

| Metric | Before Doctrine (PR #72) | Budget | After Doctrine (PR #73) | Speedup / Reduction |
|---|---:|---:|---:|---:|
| `quadratic_identity` on `control_zero` (`y^3 = x^6 + 2x + 27`) | ~434,000 ms | < 100 ms | **0.06 ms** | **7,600,000×** |
| `quadratic_identity` on `t75_r4c1_ctrl` | 5,930 ms | < 100 ms | **0.05 ms** | **112,000×** |
| `compose.discover_context` on `quartic_ctrl_15` | 58.12 ms | < 100 ms | **0.15 ms** | **387×** |
| `algebraic_cert.discover` on `quartic_ctrl_15` | 2.17 ms | < 100 ms | **0.05 ms** | **44×** |
| `descent2` on `quartic_ctrl_15` / `quartic_ctrl_5` | ~2 ms | < 50 ms | **0.003 ms** | **~660×** |
| `descent2` 5 live quartics (lines / bytes / `norm_num`) | 3,745 / 326 KB / 1,974 | < 650 / — / < 300 | **636 / 85 KB / 253** | **5.9× / 3.8× / 7.8×** |
| `lrat` `int_k4` (lines / clauses / `simp_all` / `by_cases`) | 164 / 34 / 30 / 60 | < 90 / < 34 / 0 / 0 | **78 / 22 / 0 / 0** | **2.1×** (0 search tactics) |
| `lrat` `x^2 + y^2 = 15` (lines / clauses / `simp_all` / `by_cases`) | 415 / 93 / 91 / 182 | < 180 / < 93 / 0 / 0 | **154 / 51 / 0 / 0** | **2.7×** (0 search tactics) |
| `reciprocity` quartic / cubic emitted proof (lines) | 45–55 | ≤ 22 | **12 / 14** | **3.5–4×** |
| `algebraic_cert` diamond ILP + decoys (bare `linarith` / decoys) | 5 / kept | 0 / pruned | **0 / pruned** | 100% pruned |

### Ubuntu-24.04 CI Per-Module Timings (PR #72 `70cfb5b` vs. PR #73 `d8e1e7e`)

| CI Test Module | PR #72 | PR #73 | Change |
|---|---:|---:|---:|
| `tests.test_quadratic_identity` (22 tests) | 493 s | **315 s** | **−36%** *(faster than pre-PR#72's 352 s)* |
| `tests.test_family_cover` (7 tests) | 111 s | **27 s** | **4.1× faster** |
| `tests.test_exhaustive` (8 tests) | 183 s | **117 s** | **−36%** |
| `tests.test_discovery` (4 tests) | 76 s | **46 s** | **−39%** *(faster than pre-PR#72's 55 s)* |
| `tests.test_conic` (4 tests) | 124 s | **85 s** | **−31%** *(faster than pre-PR#72's 94 s)* |
| `tests.test_algebraic_cert` (4 tests) | 89 s | **61 s** | **−31%** |
| `tests.test_lrat` (6 tests) | 33 s | **23 s** | **−30%** |
| `tests.test_jump` (6 tests) | 229 s | **164 s** | **−28%** *(matches pre-PR#72's 165 s)* |
| `tests.test_root_obstruction` (6 tests) | 157 s | **127 s** | **−19%** |
| `tests.test_pure_order` (4 tests) | 129 s | **108 s** | **−16%** |
| `tests.test_compose` (18 tests) | 200 s | **180 s** | **−10%** *(faster than pre-PR#72's 187 s)* |
| `tests.test_performance_doctrine` | — | **0 s** | Automated doctrine gate |
