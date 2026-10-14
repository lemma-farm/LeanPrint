"""Rebuild the example, run regressions, and verify byte-for-byte reproducibility."""
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys

from verify_statements import verify

HERE = Path(__file__).resolve().parents[1]
ROOT = HERE.parents[1]
OUT = ROOT / 'output/pdf'


def run(argv, env=None):
    subprocess.run(argv, cwd=ROOT, env=env, check=True)


def hashes():
    names = ['ckn-expressions.json', 'caffarelli-kohn-nirenberg.tex',
             'caffarelli-kohn-nirenberg.pdf', 'caffarelli-kohn-nirenberg.audit.json',
             'ckn-reference.json']
    result = {n: hashlib.sha256((OUT/n).read_bytes()).hexdigest() for n in names}
    if os.environ.get('LEANPRINT_VERSO_PROJECT'):
        html = ROOT / 'output/reference/ckn/html-single/index.html'
        result['reference/index.html'] = hashlib.sha256(html.read_bytes()).hexdigest()
    return result


def reference_html():
    if os.environ.get('LEANPRINT_VERSO_PROJECT'):
        run([sys.executable, str(HERE/'build.py'), str(HERE/'examples/CKN.lean'),
             '--input', str(OUT/'ckn-reference.json'), '--output', str(ROOT/'output/reference/ckn'),
             '--layout-only'])


command = [sys.executable, str(HERE/'build.py'), str(HERE/'examples/CKN.lean'),
           '--input', str(OUT/'ckn-expressions.json'),
           '--output', str(OUT/'caffarelli-kohn-nirenberg.tex')]
run(command)
env = os.environ.copy()
env['LEAN_PATH'] = str(ROOT/'.lake/build/leanprint') + os.pathsep + env.get('LEAN_PATH', '')
# Include every standalone regression fixture, including the shared math rules.
run(['lake', 'build', 'LeanPrint'])
for fixture in sorted((HERE/'tests').glob('*.lean')):
    run(['lake', 'env', 'lean', str(fixture)], env)
reference_html()
run([sys.executable, '-m', 'unittest', 'discover', '-s', str(HERE/'tests'), '-p', 'test_*.py'])
verified_types = verify()
first = hashes()
run(command + ['--no-screenshots'])
reference_html()
second = hashes()
assert first == second, 'A fresh build changed an artifact'
js = json.loads((OUT/'ckn-expressions.json').read_text())
report = {'reproducible': True, 'kernelCheckedTheoremTypes': verified_types, 'sha256': second,
          'leanAssertions': (HERE/'tests/Renderer.lean').read_text().count('\n#renders '),
          'negativeRegistrationChecks': (HERE/'tests/Renderer.lean').read_text().count('#guard_msgs in'),
          'pythonTests': sum(p.read_text().count('    def test_') for p in (HERE/'tests').glob('test_*.py')),
          'referenceEntries': len(json.loads((OUT/'ckn-reference.json').read_text())['declarations']),
          'versoHtmlRebuilt': bool(os.environ.get('LEANPRINT_VERSO_PROJECT')),
          'declarations': len(js['declarations']),
          'structureFields': sum(len(d.get('fields', [])) for d in js['declarations']),
          'sourceProofPlaceholders': sum(d.get('hasSorry', False) for d in js['declarations']),
          'testedScope': 'CKN plus synthetic fixtures; no held-out corpus evaluation'}
(OUT/'ckn-validation.json').write_text(json.dumps(report, indent=2)+'\n')
print(json.dumps(report, indent=2))
