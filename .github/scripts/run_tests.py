"""Run one shard of the unit tests, as CI does, and fail on any skip.

The live tests skip when lean, leanexport or nanoda_bin is missing, so a
skip means the toolchain is incomplete. Test modules are packed across shards
by deterministic Longest-Processing-Time-First (Graham 1969) scheduling using
recorded CI durations so wall-clock time stays balanced. Run from the root:

    lake env python3 -BS .github/scripts/run_tests.py --shard 0 --shards 8
    python3 -BS .github/scripts/run_tests.py --shards 8 --list
"""
import argparse
from collections import defaultdict
import os
from pathlib import Path
import sys
import time
import unittest

ROOT = Path(__file__).resolve().parents[2]

# Measured Ubuntu-24.04 CI durations (seconds) used for deterministic LPT shard packing.
# Any unlisted test module gets DEFAULT_WEIGHT so new suites stay balanced automatically.
WEIGHTS = {
    'tests.test_quadratic_identity': 320,
    'tests.test_compose': 210,
    'tests.test_linked_identity': 170,
    'tests.test_root_obstruction': 140,
    'tests.test_quotient': 130,
    'tests.test_jump': 125,
    'tests.test_descent2': 115,
    'tests.test_pure_order': 115,
    'tests.test_norm_factor': 107,
    'tests.test_exhaustive': 107,
    'tests.test_cubic': 106,
    'tests.test_transport': 99,
    'tests.test_reciprocity': 79,
    'tests.test_conic': 76,
    'tests.test_divisor_cover': 73,
    'tests.test_coupled': 70,
    'tests.test_cube_descent': 65,
    'tests.test_reductions': 55,
    'tests.test_theorems': 49,
    'tests.test_integrality': 47,
    'tests.test_forced': 42,
    'tests.test_quadratic_divisor': 42,
    'tests.test_algebraic_cert': 40,
    'tests.test_power_gap': 40,
    'tests.test_discovery': 40,
    'tests.test_root_spacing': 37,
    'tests.test_family_cover': 35,
    'tests.test_tangent_cover': 34,
    'tests.test_manifest': 31,
    'tests.test_refutation': 25,
    'tests.test_trust': 24,
    'tests.test_lrat': 23,
    'tests.test_near_square': 22,
    'tests.test_exact_partition': 21,
    'tests.test_quadratic_gap': 21,
    'tests.test_paired_forms': 6,
    'tests.test_performance_doctrine': 1,
    'tests.test_additive': 1,
    'tests.test_affine_image': 1,
    'tests.test_cli': 1,
    'tests.test_gaps': 1,
    'tests.test_products': 1,
}
DEFAULT_WEIGHT = 30


def assign_shards(names, shards):
    """Graham (1969) LPT greedy bin-packing of test modules into balanced shards."""
    buckets = [[] for _ in range(shards)]
    loads = [0] * shards
    ordered = sorted(names, key=lambda n: (-WEIGHTS.get(n, DEFAULT_WEIGHT), n))
    for name in ordered:
        idx = min(range(shards), key=lambda i: (loads[i], len(buckets[i]), i))
        buckets[idx].append(name)
        loads[idx] += WEIGHTS.get(name, DEFAULT_WEIGHT)
    for bucket in buckets:
        bucket.sort()
    return buckets


def flatten(suite):
    for test in suite:
        if isinstance(test, unittest.TestSuite):
            yield from flatten(test)
        else:
            yield test


def main():
    parser = argparse.ArgumentParser(description=__doc__,
                                     formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument('--shard', type=int, default=0, help='zero-based shard index')
    parser.add_argument('--shards', type=int, default=1, help='number of shards')
    parser.add_argument('--list', action='store_true', help='print every shard and exit')
    args = parser.parse_args()
    if not 0 <= args.shard < args.shards:
        parser.error('expected 0 <= --shard < --shards')
    os.chdir(ROOT)
    sys.path.insert(0, str(ROOT))
    loader = unittest.TestLoader()
    suite = loader.discover(str(ROOT), top_level_dir=str(ROOT))
    if loader.errors:
        print(*loader.errors, sep='\n', file=sys.stderr)
        sys.exit('test discovery failed')
    modules = defaultdict(list)
    for test in flatten(suite):
        modules[type(test).__module__].append(test)
    names = sorted(modules)
    shards = assign_shards(names, args.shards)
    if args.list:
        for shard, chosen in enumerate(shards):
            count = sum(len(modules[name]) for name in chosen)
            est = sum(WEIGHTS.get(name, DEFAULT_WEIGHT) for name in chosen)
            print(f'{shard}: {count} tests (~{est}s) in', ' '.join(chosen))
        return
    runner = unittest.TextTestRunner(stream=sys.stdout, verbosity=2)
    rows, bad = [], []
    for name in shards[args.shard]:
        start = time.monotonic()
        result = runner.run(unittest.TestSuite(modules[name]))
        problems = (len(result.failures) + len(result.errors) + len(result.skipped)
                    + len(result.unexpectedSuccesses))
        rows.append((name, result.testsRun, problems, time.monotonic() - start))
        if problems:
            bad.append(name)
    print('\nModule durations')
    for name, run, problems, seconds in rows:
        print(f'  {name}: {run} tests, {seconds:.0f} s'
              + (f', {problems} failed, errored or skipped' if problems else ''))
    summary = os.environ.get('GITHUB_STEP_SUMMARY')
    if summary:
        with open(summary, 'a') as f:
            f.write('| Module | Tests | Problems | Seconds |\n|---|---:|---:|---:|\n')
            f.writelines(f'| `{name}` | {run} | {problems} | {seconds:.0f} |\n'
                         for name, run, problems, seconds in rows)
    if bad:
        sys.exit('failures, errors or skips in ' + ', '.join(bad))


if __name__ == '__main__':
    main()
