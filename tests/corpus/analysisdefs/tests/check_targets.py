"""Build all target documents and check coverage and byte-for-byte reproducibility."""
import hashlib
import json
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[3]
HERE = ROOT / 'tools/leanprint'
OUT = ROOT / 'output/pdf'


def run(*args):
    subprocess.run(args, cwd=ROOT, check=True)


def hashes(stem, input_stem):
    return {suffix: hashlib.sha256((OUT / ((input_stem if suffix == '.json' else stem) + suffix)).read_bytes()).hexdigest()
            for suffix in ('.json', '.tex', '.pdf', '.audit.json')}


report = {}
for name, count, fields in [('Heat', 4, 0), ('KdV', 9, 10), ('CKN', 9, 10)]:
    input_stem = name.lower() + '-targets'
    stem = 'kdv-scoped' if name == 'KdV' else input_stem
    command = [sys.executable, str(HERE / 'build.py'), str(HERE / 'targets' / (name + '.lean')),
               '--input', str(OUT / (input_stem + '.json')), '--output', str(OUT / (stem + '.tex'))]
    run(*command)
    data = json.loads((OUT / (input_stem + '.json')).read_text())
    audit = json.loads((OUT / (stem + '.audit.json')).read_text())
    assert len(data['declarations']) == count
    assert not any(d['hasSorry'] for d in data['declarations'])
    assert len(audit['fields']) == fields
    assert audit['declarations'] == [d['name'] for d in data['declarations']]
    first = hashes(stem, input_stem)
    run(*command, '--no-screenshots')
    assert hashes(stem, input_stem) == first, f'{name} is not reproducible'
    report[name] = {'declarations': count, 'structureFields': fields, 'sha256': first}

run(sys.executable, str(HERE / 'tests/verify_targets.py'))
result = {'reproducible': True, 'proofPlaceholders': 0, 'documents': report}
(OUT / 'targets-validation.json').write_text(json.dumps(result, indent=2) + '\n')
print(json.dumps(result, indent=2))
