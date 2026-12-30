# Adynatos changelog

What changed, newest first. Dates are those of the merge.

[README](README.md) · [Documentation](docs/README.md) · [Contributing](CONTRIBUTING.md)

## Unreleased

### 2026-12-30

- Extended `lean/Probe.lean` to extract full integer constraint contexts (`inequalities`, `disequalities`, `nonzeros`, `disjunctions`, `int_vars`) up to reflection depth 32, added an arbitrary-variable/arbitrary-degree sparse polynomial module (`engine/poly.py`), and generalized `engine/compose.py` into a full-context AND/OR solver (elimination, translation, unimodular shear, disjunction/product/divisor/interval/sign/residue splits) composing with all leaf engines.
- Added the certified algebraic and ILP engine (`lean/AlgebraicCert.lean`, `engine/algebraic_cert.py`): exact rational two-phase simplex Farkas proofs, Chvátal–Gomory rounding cuts, integer branch-and-bound, exact LDLᵀ SOS / Positivstellensatz refutations and bounding boxes, and degree-bounded Buchberger Nullstellensatz over arbitrary variables.
- Added a kernel-checked SAT/LRAT backend (`lean/Lrat.lean`, `engine/lrat.py`, `adynatos lrat` CLI): pure-Python CDCL with 1-UIP learning and verified RUP + deletion LRAT proof logging checked by `decide +kernel` (zero `native_decide`, zero extra axioms), covering CNF, graph $k$-coloring, pigeonhole, and SOS/box-bounded integer systems.
- Added certified 2-descent (`lean/Descent2.lean`, `engine/descent2.py`) settling 8 of 10 `quartic_*` benchmarks in `benchmarks/transfer100.json` via Fermat's right-triangle theorem, Sophie Germain factorization, Pythagorean 2-descent, and kernel-checked local obstructions; added generalized cubic ($d \in \{2, -2, 4, -4\}$) and Gauss quartic ($d \in \{2, 8\}$) reciprocity (`lean/Reciprocity.lean`, `engine/reciprocity.py`); and extended `quadratic_identity` to degree-3 cubics and quadratic-in-$y$ curves (`sum_pos`), settling `t73_r3c3` (Table 7.3 18/18), `t75_r3c2`, `t75_r3c3`, and `t75_r4c1`.

### 2026-12-29

- `theorems.py` now caches the five static search `.olean` modules (`AdynatosCatalogue`, `AdynatosResidues`, `AdynatosForward`, `AdynatosRules` and `Probe`) under `ADYNATOS_CACHE_DIR` / `$XDG_CACHE_HOME/adynatos/oleans` keyed by Lean version, source hashes and imported Mathlib `.olean` fingerprints (disable with `ADYNATOS_NO_CACHE=1`), cutting repeated search cold-start time without affecting saved sources or `recheck.py --rebuild`.
- Fixed `claims_text` in `theorems.py` so `Claims.lean` no longer re-inlines `AdynatosResidues` when `Steps.lean` already imports it via `conic`, `divisor_cover` or a composed `quadratic_identity` seed.
- Hardened `recheck.py` to require exact `inputs.json` case-set equality (even if `round_limit` is absent), unique roots, valid statuses with no theorem attached to `UNKNOWN` entries and parenthesized statements in `Bound.lean`; documented that `--rebuild` executes saved Lean sources and should only be used on trusted directories. Tightened `leanpipe.untrusted` comment/string stripping and multi-flag `decide +native` detection.
- Split `engine/quadratic_identity.py` into `engine/curve_forms.py`, `engine/quadratic_identity_emit.py` and `engine/quadratic_identity.py`, bounded Pollard's rho, prime size and the residue-solutions cache, and computed the `strip` exponent dynamically per branch instead of hardcoding `8`.
- Updated the `README.md` install step to `lake exe cache get` (matching CI and covering all `lean/` Mathlib imports), moved `test_*.py` into `tests/`, aligned `test_paired_forms.py`'s skip guard, added `[project.optional-dependencies] yaml` in `pyproject.toml`, and silenced unnecessary checker warnings and state leaks in `adynatos/cli.py`.
- After its first 150,000 candidates the [quadratic identity search](docs/reference.md#quadratic-identities-on-cubic-curves) now goes on with the linear H alone, up to the coefficient sum 32, which makes 441,992 candidates on a curve it does not settle. The quadratic H of a height outnumber the linear ones several times over, so the linear H reach much further for the same work. In the two run batches of the [second held-out test](https://github.com/Porismo/Adynatos-research/blob/main/heldout/size35-length12/README.md) this proves 2 curves that the engine left unknown, one in each batch, and neither of their controls. Both batches were already run, so these are not held-out results. A search that fails takes about twice as long as before. Of the 67 proofs the engine had in those batches 3 change, and so does that of one known curve, because an image that the engine reads earlier now has an identity among the added candidates.
- The [quadratic identity search](docs/reference.md#quadratic-identities-on-cubic-curves) now reads a curve y³ + a(x)y² + b(x)y + c(x) = 0 whose c has any degree from four up, where it read degree four alone. Through a claim that is degree five to eight, because the reader that the methods share takes total degree at most eight. The search and the Lean proof did not depend on the degree, apart from a table of powers in the screen. It proves 3 curves with c of degree five in the second run batch of the [second held-out test](https://github.com/Porismo/Adynatos-research/blob/main/heldout/size35-length12/README.md) and none of their 3 controls. That batch was already run, so this is not a held-out result. No proof on a quartic changes.
- The [quadratic identity search](docs/reference.md#quadratic-identities-on-cubic-curves) now sweeps primes up to 5,000 in Lean. It used to give up an identity whose Bezout constant kept a prime above 400 that the symbol does not rule out. In the two run batches of the [second held-out test](https://github.com/Porismo/Adynatos-research/blob/main/heldout/size35-length12/README.md) this proves 4 curves that the engine left unknown, 2 in each batch, and none of their 4 controls. Both batches were already run, so these are not held-out results. Of the 67 proofs the engine had in those batches 2 change, and so does that of one known curve: on each the search now finds an identity with larger sweeps before the engine reaches the mirror that gave the proof it had.

### 2026-12-28

- A reduction now [hands its own conclusion to a method](docs/reference.md#composing-reductions-with-methods). After the scaling Y = by every solution lies on the sublattice b ∣ Y, and the scaled curve can have residue classes that none of them reaches. When no chain closes, the engine gives each scaled image, with its substitution, to the methods that take one. The quadratic identity search is the first. It reads only the classes that the solutions reach and writes its step for the equation as written, so Lean never sees the scaled curve. Of the 19 curves in the two run batches of the [second held-out test](https://github.com/Porismo/Adynatos-research/blob/main/heldout/size35-length12/README.md) that the engine left unknown and that the search reads only after a scaling, it proves 5 and none of their 19 controls. With them it proves 32 of the 61 curves of the first batch and 35 of the 58 that the second batch scores. The change was developed on both batches, so these are not held-out results. On 427 benchmark cases the engine writes the same seeds and the same Lean as before, byte for byte.

### 2026-12-26

- The engine now [composes reductions with its methods](docs/reference.md#composing-reductions-with-methods). A method can say what it reads of one polynomial. When no method has a step for an equation as written, the engine looks for a chain of at most two reductions to an equation that such a method takes and has not searched, and Lean checks each reduction with `linear_combination`. There are two reductions, the mirror y ↦ −y and the scaling Y = by that makes a·yⁿ monic, and the quadratic identity search is the first method to state its input. In development runs the engine proves 21 of the 30 known curves as the certificates repository of Grechuk and Go writes them, where the search alone proves 16. It proves 30 of the 61 curves of the first batch of the [second held-out test](https://github.com/Porismo/Adynatos-research/blob/main/heldout/size35-length12/README.md), where it proved 12. That batch had already been run, so the 30 are not a held-out result.
- The methods sit in a [registry](engine/registry.py), in the order the engine tries them and with what each one reads. The steps the engine found before are unchanged.

### 2026-12-25

- The [quadratic identity search](docs/reference.md#quadratic-identities-on-cubic-curves) also takes the sign of a linear H from the discriminant of the cubic in y, where no cut works because the remainder is negative on a whole side. That lets H = y − 1 settle half of y³ + xy = x⁴ + x + 4, as in the paper. Lean now reads the residue groups of H off its residues by evaluation, not `omega`, which took minutes when many residues remain.

### 2026-12-24

- The [quadratic identity search](docs/reference.md#quadratic-identities-on-cubic-curves) now proves that a linear H is positive even when completing the square leaves a remainder that is negative for some x, by showing that the curve has no integer point over those x. It also combines two identities that each settle only some residue classes modulo a power of one prime. Rerun as a [second known set](https://github.com/Porismo/Adynatos-research/blob/main/known/open34-pairs/README.md), it proves 21 of the 30 curves of the held-out test and none of their controls.
- The [quadratic identity search](docs/reference.md#quadratic-identities-on-cubic-curves) settles curves y³ + a(x)y² + b(x)y + c(x) = 0 with c of degree four by the argument of Grechuk and Go. It finds the identity HT = U² + dV² from the equation alone, and Lean checks the symbol, the residue classes and the excluded primes. Rerun as a [known set](https://github.com/Porismo/Adynatos-research/blob/main/known/open34/README.md), it proves 15 of the 30 curves of the held-out test and none of their controls.
- The project now lives at [github.com/Porismo/Adynatos](https://github.com/Porismo/Adynatos). GitHub redirects the old address.
- The README, the documentation and this changelog follow the structure shared by every Porismo project.
- The README now opens with the arguments the search finds and how to check a result without trusting the search.
- [`recheck.py --rebuild`](docs/reference.md#verify-or-rebuild) binds a saved export to its sources and to the statements in `audit.json`. Without the flag, theorem search results must also match `inputs.json`.
- Replay now refuses modules that use `sorry` or native evaluation. The previous check looked for text that Lean 4.37 never prints, so it could not fire.
- The install command fetches three more mathlib modules that the catalogue imports.
- Every pull request now runs the tests and replays every committed proof in [continuous integration](.github/workflows/ci.yml).
- Other Lake packages can now require Adynatos and `import Adynatos` to use [the tactic](docs/reference.md#use-the-tactic-in-lean). Its Lean modules moved into `lean/`, and the module once named `Adynatos` is now `SquareCube`.
- The research, the three-cubes pilot and their saved proofs moved to [Adynatos-research](https://github.com/Porismo/Adynatos-research), which pins the Adynatos commit they ran on. This repository keeps the engine, its tests, the benchmarks and two [saved proofs](examples/README.md). Its tracked files shrink from 77 MB to under 5 MB.
- Theorem search finds the Lean prerequisites of its two norm laws in `lean/`, so it no longer imports research code.
- `recheck.py` and `catalogue.py --replay` now need the folder to check. Their defaults pointed at evidence that moved.
- `pip install git+https://github.com/Porismo/Adynatos.git` installs the `adynatos` command, which runs the engine from any Lake package that requires Adynatos. See [Run the engine from your own package](docs/reference.md#run-the-engine-from-your-own-package).
- The [benchmarks](benchmarks/README.md#held-out-test-on-thirty-open-curves) report a held-out test on 30 curves that were open until 2026, frozen before its one run. Adynatos proved none of them, and neither did `grind` or `aesop`.

### 2026-12-22

- [Paired norm reductions](https://github.com/Porismo/Adynatos-research/blob/main/research/known_cubics/transfer.md) add three automatic exclusions using supplied field laws. The [one-place repair](https://github.com/Porismo/Adynatos-research/blob/main/research/known_cubics/arguments.md#a-direct-test-of-the-affine-claim-at-71) only tests the scope of an obstruction.

- [Norm descent and power substitutions](https://github.com/Porismo/Adynatos-research/blob/main/research/known_cubics/arguments.md) give five additional certified exclusions on the frozen cubic benchmark. [Paired characters](https://github.com/Porismo/Adynatos-research/blob/main/research/known_cubics/README.md#what-the-remaining-cases-taught-us) also produce necessary prime conditions. A conditional result cannot close the parent claim.

- [Polynomial reductions](https://github.com/Porismo/Adynatos-research/blob/main/research/reductions/README.md) add automatic discovery, checked open cases and recomposition. A separate theorem covers both signs of all seven modular relaxations.

- [Exhaustive refutation](https://github.com/Porismo/Adynatos-research/blob/main/research/refutation/README.md) adds a common proof tree, a finite constraint interface and signed sum-product search. The [limit theorem](https://github.com/Porismo/Adynatos-research/blob/main/research/refutation/Limit.lean) checks why finite parameter windows and fixed residue projections together leave all seven cube targets open.

### 2026-12-20

- [Exhaustive arithmetic cases](benchmarks/README.md#exhaustive-arithmetic-cases) adds checked case discovery, intersection and reuse of exclusions. The [cube pilot](https://github.com/Porismo/Adynatos-research/blob/main/pilots/three_cubes/README.md#what-must-every-solution-satisfy) derives a coprime factorization for at least one pair in every solution.
- [Eliminating tangent directions](https://github.com/Porismo/Adynatos-research/blob/main/pilots/three_cubes/README.md#which-tangent-moves-survive) uses exact division to derive a finite divisor test. It excludes all 49 tested normals on three levels and leaves the seven representation problems open.
- [Descent with variable divisors](benchmarks/README.md#descent-with-variable-divisors) proved six of nine selected claims. The [tangent pilot](https://github.com/Porismo/Adynatos-research/blob/main/pilots/three_cubes/README.md#integral-tangent-moves) checks exact nonlinear moves and a necessary displacement condition.

### 2026-12-19

- [Forced substitutions](benchmarks/README.md#integral-descent-by-substitution) added integer descent for higher-degree equations. The [cubic pilot](https://github.com/Porismo/Adynatos-research/blob/main/pilots/three_cubes/README.md#global-descent) checks two limits of descent.
- [Cooperative search](https://github.com/Porismo/Adynatos/pull/5) added checked quadratic descent, case splits and proof reuse.
- [Equality propagation and premise ranking](https://github.com/Porismo/Adynatos/pull/4) added shared residue assignments and a [held-out comparison](docs/reference.md#compare-proof-coverage).
- [Global cofactor bounds](https://github.com/Porismo/Adynatos/pull/3) strengthened a necessary condition in the three-cubes pilot. [The pilot results](https://github.com/Porismo/Adynatos-research/blob/main/pilots/three_cubes/README.md#global-cofactor-test) show what the new test rules out and where it falls short.
- [Intermediate premises and modular contradictions](https://github.com/Porismo/Adynatos/pull/1) added backward search for missing premises and a Lean checker for disjoint integer residues.
- [Initial import](https://github.com/Porismo/Adynatos/commit/d78a5e1f7a1572540343c5f673f85773e4c71a33) included the theorem engine, proof catalogue, structured arithmetic certificates and three-cubes pilot.

[Full commit history](https://github.com/Porismo/Adynatos/commits/main/)
