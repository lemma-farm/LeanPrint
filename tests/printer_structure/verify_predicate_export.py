#!/usr/bin/env python3
"""Check captured source notation against actual pretty and canonical exports."""
import json
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / 'python'))
from leanprint.render_tex import declarations_of

raw = json.loads((ROOT / 'output/acceptance/predicate-export-raw.json').read_text())
plan = json.loads((ROOT / 'output/acceptance/predicate-export-plan.json').read_text())
by_name = {d['name']: d for d in raw['declarations']}
checks = 0


def require(condition, label):
    global checks
    if not condition:
        raise AssertionError(label)
    checks += 1


def walk(value):
    if isinstance(value, dict):
        yield value
        for child in value.values():
            yield from walk(child)
    elif isinstance(value, list):
        for child in value:
            yield from walk(child)


scoped = by_name['PredicateExport.scopedSet']['definition']['body']['tex']
authored = by_name['PredicateExport.authoredSet']['definition']['body']['tex']
for token in ['\\bigm|', '\\forall', '\\mathbb{Z}', '\\implies', '\\land']:
    require(token in scoped, f'unrelated notation must retain scoped token {token}')
require(scoped.count('\\implies') == 1, 'one source implication')
require('ALLNAT' not in scoped, 'unmatched Nat notation cannot label Int quantifier')
require('ALLNAT' in authored, 'matching captured Nat notation remains authored')
require('\\bigm|' not in authored, 'matching authored node stays opaque')
require('sorry' not in scoped + authored, 'no elaboration-error fallback')
canonical = {d['id']: d for d in declarations_of(plan)}
for name, tex in [('PredicateExport.scopedSet', scoped), ('PredicateExport.authoredSet', authored)]:
    require(name in canonical, f'canonical declaration {name}')
    require(any(node.get('tex') == tex for node in walk(canonical[name].get('displayBody'))),
            f'canonical display retains captured formula {name}')
print(f'Captured predicate export: {checks} assertions PASS')
