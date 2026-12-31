# AGENTS.md

Instructions for AI coding agents and automated contributors working in `Porismo/Adynatos`.

## 1. Architecture & Non-Negotiable Trust Boundary

Adynatos proves impossibility claims (Diophantine equations, polynomial/ILP systems, finite combinatorics/CSP) using an **untrusted Python search layer** (`engine/`, `theorems.py`, `manifest.py`) backed by **two independent trusted kernels** (Lean 4 and [Nanoda](https://github.com/ammkrn/nanoda_lib)).

- **Hard soundness invariant (never violate):**
  - Zero `sorry`, zero custom `axiom`, zero `native_decide`, zero `decide +native`, zero `unsafe` or `implemented_by` anywhere in `lean/*.lean` or emitted Lean proofs.
  - Every proved theorem must depend strictly on a subset of `['propext', 'Classical.choice', 'Quot.sound']` and pass both Lean and Nanoda (`leanpipe.untrusted(src, '')` must return `None`).
  - `recheck.py --rebuild` must rebuild saved proofs from source `.lean` files and match the exported proof byte for byte. Any `.olean` cache optimization must preserve copying every `.lean` source into the output directory and honor `ADYNATOS_CACHE_DIR` and `ADYNATOS_NO_CACHE=1`.

## 2. Performance Canon

This repository is governed by the single **Porismo Performance Canon** at <https://github.com/Porismo/Perf-Canon>. Every agent MUST read and follow <https://github.com/Porismo/Perf-Canon> before authoring, modifying, or reviewing any engine, Lean checker, emitter, or search path. Do not copy, paraphrase, or maintain competing local performance doctrines, rubrics, or law lists in this repository.

**Declared Substrate & Domain Profiles:**

- **Exactness & Search:** `Zero-Trust-Certified` (untrusted discovery heuristics, witness screens, and pruning are permitted only because Lean 4 + Nanoda verify every emitted proof; witness screens must never reject sublattice-restricted `Given` wrappers or incomplete parses unsoundly).
- **Substrate & Safety:** `Python + Lean 4 Kernel` (plain CPython `dict`/`heapq` in search; pure-`ℕ` GMP ASTs and structurally recursive radix `Trie`s inside Lean `decide +kernel`; zero `simp_all`, zero bare `simp`, zero unconstrained `linarith`/`nlinarith`, zero `interval_cases` over wide ranges; minimal `lean/*.lean` imports, `theorems._steps_modules` routing, content-addressed `.olean` caching via `prepare_step_module`, and no `.olean` emission for leaf queries).
- **Concurrency & Cadence:** `Single-Threaded Core` (per-search deterministic CPU execution; LPT-balanced CI shards in `.github/scripts/run_tests.py`).
- **Verification:** `Dual-Kernel Formal` (Lean 4 + Nanoda, standard axioms only, byte-for-byte `recheck.py --rebuild`).

When adding a new engine or emitter, add corresponding proof-size, tactic-hygiene, import-closure, and solvable-control assertions to [`tests/test_performance_doctrine.py`](tests/test_performance_doctrine.py).

## 3. Repository Layout

- `theorems.py` — main theorem-search driver, `.olean` caching, step-module routing, and `Claims.lean` replay.
- `engine/` — untrusted discovery methods (`registry.py` defines method order; note `tests/test_compose.py:Registry.test_order`), sparse polynomial core (`poly.py`), Lean/Nanoda pipeline (`leanpipe.py`).
- `lean/` — trusted Lean 4 certificate checkers and tactics (`lakefile.toml` builds the `Adynatos` tactic library; other files are compiled per run and cached by content hash).
- `tests/` — unit and live Lean + Nanoda test suites (sharded across 8 CI jobs via `.github/scripts/run_tests.py`).
- `docs/` — user guide and technical reference.

## 4. Verification & Pull Request Rules

Always activate elan (`export PATH="$HOME/.elan/bin:$PATH"`) and run commands from the repository root with `lake env`:

```sh
# 1. Automated Performance Canon & soundness checks (< 1 s)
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
