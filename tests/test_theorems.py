"""Check the regression corpus, claims rendering, caching and tampering rejection."""
import json
import os
from pathlib import Path
import shutil
import tempfile
import unittest
from unittest import mock

import catalogue
from recheck import recheck
from theorems import MODULES, ROOT, claims_text, prepare_modules, search, tool, tool_env
from leanpipe import printed_root

TOOLS = all(shutil.which(x, path=tool_env()['PATH']) for x in ('lean', 'leanexport', 'nanoda_bin'))


def read(path):
    return json.loads((ROOT/path).read_text())


class CatalogueTests(unittest.TestCase):

    def test_binder_headers(self):
        self.assertTrue(printed_root('theorem Goal (n : Nat) :', 'Goal'))
        self.assertTrue(printed_root('theorem Goal :', 'Goal'))
        self.assertFalse(printed_root('theorem Goal_extra :', 'Goal'))
        self.assertFalse(printed_root('theorem Goal.sub :', 'Goal'))
        self.assertFalse(printed_root('axiom Goal :', 'Goal'))

    def test_tampering(self):
        with tempfile.TemporaryDirectory() as tmp:
            dst = Path(tmp)
            (dst/'SHA256SUMS').write_text('0'*64+'  catalogue.json\n')
            (dst/'catalogue.json').write_text('{}')
            with self.assertRaisesRegex(RuntimeError,'changed'):
                catalogue.replay(dst)
            with self.assertRaisesRegex(RuntimeError,'missing exported theorem'):
                raw = dst/'proof.ndjson'
                raw.write_text('{"meta":{}}\n{"in":1,"str":{"pre":0,"str":"AdynatosRule0"}}\n')
                catalogue.audit_export(raw,['AdynatosRule0'])
            with self.assertRaisesRegex(RuntimeError,'fresh'):
                search({'example':'False'},1,dst)

    def test_claims_text_tracks_transitive_residues(self):
        # Steps.lean imports AdynatosResidues for conic, divisor_cover and composed
        # quadratic_identity seeds, so Claims.lean must not inline AdynatosResidues again.
        residue_row = dict(status='PROVED', theorem='AdynatosClaim_mod',
                           statement='∀ x : ℤ, x^2 = 3 → False',
                           term='Adynatos.Residues.reject ...')
        for label, seed in [
            ('conic', dict(method='conic', name='AdynatosStep0', plan={})),
            ('divisor_cover', dict(method='divisor_cover', name='AdynatosStep0', plan={})),
            ('compose_qi', dict(method='compose', name='AdynatosStep1',
                                plan=dict(seed=dict(method='quadratic_identity',
                                                    name='AdynatosStep0', plan={})))),
        ]:
            with self.subTest(label):
                rows = {
                    'mod': residue_row,
                    'step': dict(status='PROVED', theorem='AdynatosClaim_step',
                                 statement='True', term=seed['name'], seed=seed),
                }
                text = claims_text(rows)
                self.assertIn('import Steps\n', text)
                self.assertNotIn('namespace Adynatos.Residues', text)
        # By contrast, a Jump-only Steps.lean does not import AdynatosResidues.
        rows = {
            'mod': residue_row,
            'step': dict(status='PROVED', theorem='AdynatosClaim_step', statement='True',
                         term='AdynatosStep0', seed=dict(method='jump', name='AdynatosStep0', plan={})),
        }
        text = claims_text(rows)
        self.assertIn('import Steps\n', text)
        self.assertIn('namespace Adynatos.Residues', text)

    @unittest.skipUnless(TOOLS, 'Lean and Nanoda required')
    def test_olean_cache_reuses_compiled_modules_and_rebuilds(self):
        cases = {'mod': '∀ x y n : ℤ, x^2 + y^2 = 4*n + 3 → False'}
        with tempfile.TemporaryDirectory() as tmp:
            cache = Path(tmp)/'cache'
            with mock.patch.dict(os.environ, {'ADYNATOS_CACHE_DIR': str(cache), 'ADYNATOS_NO_CACHE': ''}):
                out1 = Path(tmp)/'run1'
                audit1 = search(cases, 2, out1)
                self.assertEqual((audit1['lean'], audit1['nanoda']), ('PASS', 'PASS'))
                entries = [p for p in cache.iterdir() if p.is_dir() and not p.name.startswith('.')]
                self.assertEqual(len(entries), 1)
                for mod in MODULES:
                    self.assertTrue((entries[0]/(mod+'.olean')).is_file())
                # Direct call proves cache hit invokes zero compilations for MODULES.
                hit_src = Path(tmp)/'hit'
                hit_src.mkdir()
                env = tool_env()
                def must_not_compile(mod):
                    raise AssertionError(f'cache miss for {mod}')
                prepare_modules(hit_src, env, tool('lean', env), must_not_compile)
                for mod in MODULES:
                    self.assertTrue((hit_src/(mod+'.olean')).is_file())
                # Second run must reuse the cache and still produce byte-for-byte rebuildable exports.
                out2 = Path(tmp)/'run2'
                audit2 = search(cases, 2, out2)
                self.assertEqual((audit2['lean'], audit2['nanoda']), ('PASS', 'PASS'))
                self.assertEqual(audit2['proof_format'], 'lean_terms')
                recheck(out1, quiet=True, rebuild=True)
                recheck(out2, quiet=True, rebuild=True)
                # Also verify tactic-replayed exports rebuild identically from cached .oleans.
                out3 = Path(tmp)/'run3'
                audit3 = search(cases, 2, out3, replay_tactic=True)
                self.assertEqual((audit3['lean'], audit3['nanoda']), ('PASS', 'PASS'))
                self.assertEqual(audit3['proof_format'], 'lean_tactic')
                recheck(out3, quiet=True, rebuild=True)


if __name__ == '__main__':
    unittest.main()
