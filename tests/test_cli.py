"""The adynatos command runs each script as a checkout would."""
import contextlib
import io
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import unittest
from unittest import mock

try:
    import tomllib
except ImportError:  # Python 3.10
    tomllib = None

from adynatos import cli

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT/'engine'))
from leanpipe import tool_env  # noqa: E402


class CommandTests(unittest.TestCase):
    def test_every_command_names_a_script(self):
        for name, (script, _, _) in cli.COMMANDS.items():
            with self.subTest(name):
                self.assertTrue((ROOT/script).is_file())

    def test_a_checkout_runs_in_place(self):
        self.assertEqual(cli.ROOT, ROOT)

    def test_help_lists_every_command(self):
        out = io.StringIO()
        with contextlib.redirect_stdout(out):
            self.assertEqual(cli.main([]), 0)
        for name in cli.COMMANDS:
            self.assertIn(f'  {name} ', out.getvalue())

    def test_unknown_command_fails(self):
        with contextlib.redirect_stdout(io.StringIO()), contextlib.redirect_stderr(io.StringIO()):
            self.assertEqual(cli.main(['nope']), 2)

    def test_required_checkers(self):
        self.assertEqual(cli.required_checkers('compile_manifest', ['circle.json']), ())
        self.assertEqual(cli.required_checkers('check', ['a.json', 'b.json']), ())
        self.assertEqual(cli.required_checkers('recheck', ['examples/lemmas']), ('nanoda_bin',))
        self.assertEqual(cli.required_checkers('recheck', ['--rebuild', 'examples/lemmas']), cli.CHECKERS)
        self.assertEqual(cli.required_checkers('catalogue', ['--replay', 'inv']), ('nanoda_bin',))
        self.assertEqual(cli.required_checkers('catalogue', ['--build', 'inv']), cli.CHECKERS)
        self.assertEqual(cli.required_checkers('prove', ['in.json', 'out.json']), ())
        self.assertEqual(cli.required_checkers('prove', ['in.json', 'out.json', '--lean', 'dir']), ('lean',))
        self.assertEqual(cli.required_checkers('prove', ['in.json', 'out.json', '--lean', 'dir', '--nanoda']),
                         cli.CHECKERS)
        self.assertEqual(cli.required_checkers('manifest', ['--help']), ())
        self.assertEqual(cli.required_checkers('manifest', ['circle.json', '--out', 'p']), cli.CHECKERS)
        self.assertEqual(cli.required_checkers('lrat', ['--cases', 'c.json', '--out', 'o', '--no-lean']), ())
        self.assertEqual(cli.required_checkers('lrat', ['--cases', 'c.json', '--out', 'o']), cli.CHECKERS)

    def test_pure_python_command_does_not_warn_and_restores_state(self):
        out, err = io.StringIO(), io.StringIO()
        before_path, before_argv = list(sys.path), list(sys.argv)
        with (mock.patch.dict(os.environ, {'PATH': ''}),
              contextlib.redirect_stdout(out),
              contextlib.redirect_stderr(err)):
            rc = cli.main(['compile_manifest', str(ROOT/'benchmarks/circle.json')])
        self.assertEqual(rc, 0)
        self.assertEqual(err.getvalue(), '')
        self.assertEqual(sys.path, before_path)
        self.assertEqual(sys.argv, before_argv)
        compiled = json.loads(out.getvalue())
        self.assertIn('False', compiled['compiled'])

    @unittest.skipIf(tomllib is None, 'tomllib needs Python 3.11')
    def test_the_wheel_carries_every_script_and_its_data(self):
        config = tomllib.loads((ROOT/'pyproject.toml').read_text())
        shipped = set(config['tool']['hatch']['build']['targets']['wheel']['force-include'])
        tracked = subprocess.run(['git', 'ls-files', '*.py'], cwd=ROOT, check=True,
                                 capture_output=True, text=True).stdout.split()
        scripts = {name for name in tracked if '/' not in name and not name.startswith('test_')}
        self.assertLessEqual(scripts, shipped)
        # What the scripts read from the checkout.
        self.assertLessEqual({'engine', 'lean', 'lean-toolchain', 'theorem_cases.json',
                              'benchmarks/holdout.json'}, shipped)
        self.assertIn('yaml', config['project']['optional-dependencies'])

    @unittest.skipUnless(shutil.which('nanoda_bin', path=tool_env()['PATH']), 'Nanoda required')
    def test_recheck_through_the_command(self):
        result = subprocess.run([sys.executable, '-BS', '-m', 'adynatos', 'recheck', 'examples/lemmas'],
                                cwd=ROOT, env=tool_env(), capture_output=True, text=True)
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn('no errors', result.stdout)


if __name__ == '__main__':
    unittest.main()
