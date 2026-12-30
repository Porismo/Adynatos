# AGENTS.md

Instructions for AI coding agents and automated contributors working in `Porismo/Adynatos`.

## 1. Architecture & Non-Negotiable Trust Boundary

Adynatos proves impossibility claims (Diophantine equations, polynomial/ILP systems, finite combinatorics/CSP) using an **untrusted Python search layer** (`engine/`, `theorems.py`, `manifest.py`) backed by **two independent trusted kernels** (Lean 4 and [Nanoda](https://github.com/ammkrn/nanoda_lib)).

- **Hard soundness invariant (never violate):**
  - Zero `sorry`, zero custom `axiom`, zero `native_decide`, zero `decide +native`, zero `unsafe` or `implemented_by` anywhere in `lean/*.lean` or emitted Lean proofs.
  - Every proved theorem must depend strictly on a subset of `['propext', 'Classical.choice', 'Quot.sound']` and pass both Lean and Nanoda (`leanpipe.untrusted(src, '')` must return `None`).
  - `recheck.py --rebuild` must rebuild saved proofs from source `.lean` files and match the exported proof byte for byte. Any `.olean` cache optimization must preserve copying every `.lean` source into the output directory and honor `ADYNATOS_CACHE_DIR` and `ADYNATOS_NO_CACHE=1`.

## 2. Mandatory Performance Doctrine

**Every agent MUST read and strictly follow [`docs/performance-doctrine.md`](docs/performance-doctrine.md) before authoring, modifying, or reviewing any engine, Lean checker, emitter, or search path.**

The eight doctrinal principles (P1–P8) are mandatory across all original and new engines:

1. **P1. Full Decomposition & Factorization** — decompose constraints into connected components (`poly.connected_components`), block-diagonalize disjoint Gram matrices, extract primitive content (`poly.primitive`), and hoist shared prime/positivity subproofs once per branch.
2. **P2. Canonical Quotienting & Symmetry Collapse** — normalize canonical keys (`poly.canonical`), memoize canonical failed states in DAG search, and collapse exact involutions inside Lean helper theorems rather than emitting mirrored proof trees.
3. **P3. Cheap-Before-Expensive Witness & Modular Screening** — reject solvable controls in `< 100 ms` (target `< 1 ms`) via small-box witness screening (`poly.has_small_witness`, `_has_small_*_point`, `_has_small_quartic_sol`) **before** deep search, while never screening sublattice-restricted `Given` wrappers with unconstrained integer points; derive RUP/Farkas hints directly from solver state rather than rescanning databases.
4. **P4. Reflected Parameterized Checkers Over Tactic Scripts** — factor repeated proof structure into compact kernel-checked theorems in `lean/*.lean` verified via `decide +kernel`; use structurally recursive kernel-fast data structures (e.g. radix `Trie`, not `List` scans or `WellFounded.fix` inside `decide +kernel` — remember Lean 4's kernel WHNF reduces `Array` via `List`).
5. **P5. Minimal Core Extraction & Dead-Step Pruning** — strip dead CNF clauses, dead learned LRAT steps, unused SAT atoms, dead Chvátal–Gomory cuts, unused hypotheses, and redundant `h0 : g = g` transport steps before emitting Lean proofs.
6. **P6. Fraction-Free & Swell-Controlled Exact Arithmetic** — divide out integer content, avoid dead allocations and redundant eliminations, use `heapq` + Gebauer–Möller Product & Chain Criteria for Buchberger, and use plain `dict` polynomial arithmetic in hot loops.
7. **P7. Explicit-Context, Zero-Search Tactic Hygiene** — **zero `simp_all`**, **zero bare `simp`**, **zero unconstrained `linarith` / `nlinarith`** (always `simp only [...]`, `linarith only [...]`, `nlinarith only [...]`), **zero `interval_cases`** over wide numeric ranges, **`decide +kernel`** over elaborator `decide` on tables/moduli, and prefer `linear_combination` over `ring`.
8. **P8. Minimal Dependency Closure & Modular Compilation** — keep `lean/*.lean` imports minimal, split unrelated heavy libraries (as with `QuarticReciprocity.lean` vs. `Reciprocity.lean`), route only needed modules in `theorems._steps_modules`, cache static step `.olean` modules via `prepare_step_module`, and never write `.olean` files for leaf queries (`Equations.lean`, `Requests.lean`).

When adding a new engine or emitter, add corresponding proof-size, tactic-hygiene, import-closure, and solvable-control latency assertions to [`tests/test_performance_doctrine.py`](tests/test_performance_doctrine.py).

## 3. Repository Layout

- `theorems.py` — main theorem-search driver, `.olean` caching, step-module routing, and `Claims.lean` replay.
- `engine/` — untrusted discovery methods (`registry.py` defines method order; note `tests/test_compose.py:Registry.test_order`), sparse polynomial core (`poly.py`), Lean/Nanoda pipeline (`leanpipe.py`).
- `lean/` — trusted Lean 4 certificate checkers and tactics (`lakefile.toml` builds the `Adynatos` tactic library; other files are compiled per run and cached by content hash).
- `tests/` — unit and live Lean + Nanoda test suites (sharded across 8 CI jobs via `.github/scripts/run_tests.py`).
- `docs/` — user guide, technical reference, and [`docs/performance-doctrine.md`](docs/performance-doctrine.md).

## 4. Verification & Pull Request Rules

Always activate elan (`export PATH="$HOME/.elan/bin:$PATH"`) and run commands from the repository root with `lake env`:

```sh
# 1. Automated Performance Doctrine & soundness checks (< 1 s)
python3 -BS -m unittest -v tests.test_performance_doctrine

# 2. Targeted live Lean + Nanoda tests for touched modules
lake env python3 -BS -m unittest -v tests.test_<module>

# 3. Replay committed proofs & build the Lean tactic library
lake env python3 -BS .github/scripts/replay_exports.py
lake build

# 4. Run a CI shard locally (fails on ANY skipped test)
lake env python3 -BS .github/scripts/run_tests.py --shard 0 --shards 8
```

- **Zero skipped tests in CI:** CI runs `.github/scripts/run_tests.py` and fails on any skip. Guard live tests with `all(shutil.which(x, path=ENV['PATH']) for x in ('lean', 'leanexport', 'nanoda_bin'))`.
- **Paired controls:** Every new search rule or engine must include both positive benchmarks and nearby solvable false controls that stay `UNKNOWN` (see [`CONTRIBUTING.md`](CONTRIBUTING.md)).
- **Packaging:** `pyproject.toml` force-includes `engine/` and `lean/`; if you add a new top-level script or data file used by the CLI, add it to `pyproject.toml` and verify a fresh-venv `pip install .`.
- **PR conventions:** Use [Conventional Commits](https://www.conventionalcommits.org/en/v1.0.0/) PR titles, update `CHANGELOG.md` for user-visible changes, and confirm all CI checks pass before merging.
