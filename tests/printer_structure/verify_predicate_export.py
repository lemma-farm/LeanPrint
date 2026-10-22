#!/usr/bin/env python3
"""Check captured source notation against actual pretty and canonical exports."""
import json
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
from tests.reference.render_tex import declarations_of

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
# The unmatched scoped predicate is intentionally composed as logical prose,
# not an opaque copy of the original set-builder TeX. Check the visible tree;
# searching evidence could pass even if the reader had lost a condition.
require(set(canonical) == set(by_name), 'both selected predicates survive planning')
scoped_body = canonical['PredicateExport.scopedSet']['displayBody']
require(scoped_body['kind'] == 'scope' and scoped_body['label'] == 'Consists of',
        'set comprehension retains its element binder')
require(len(scoped_body['bindings']) == 1, 'exactly one comprehension binder')
x = scoped_body['bindings'][0]
require(x['tex'] == r'x\in \mathbb{N}', 'set element remains a natural number')
quantifier = scoped_body['body']
require(quantifier['kind'] == 'scope' and quantifier['label'] == 'For every',
        'unmatched Int universal remains universal')
require(len(quantifier['bindings']) == 1, 'exactly one universal binder')
y = quantifier['bindings'][0]
require(y['tex'] == r'y\in \mathbb{Z}\text{ with }y = 0',
        'integer type and implication antecedent remain in the visible restriction')
require(x['id'] != y['id'] and x['id'] and y['id'], 'distinct bound identities')
conjunction = quantifier['body']
require(conjunction['kind'] == 'group' and conjunction['role'] == 'sequence',
        'both consequent conditions remain a conjunction')
require([child['expr']['tex'] for child in conjunction['children']] == ['x = 0', 'x = 1'],
        'both independent consequent equations remain visible and ordered')
for child in conjunction['children']:
    targets = {node['target'].get('bindingId') for node in walk(child['expr']['fragments'])
               if node.get('kind') == 'reference'}
    require(x['id'] in targets and y['id'] not in targets,
            'each consequent still refers to its outer set element')
require(any(node.get('target', {}).get('bindingId') == y['id']
            for node in walk(y['formula']['fragments'])),
        'restricted universal retains its binder navigation target')

# Matching authored notation stays opaque, with the canonical formula and its
# actual displayed equation RHS exactly preserving the captured notation.
authored_body = canonical['PredicateExport.authoredSet']['displayBody']
require(authored_body['kind'] == 'formula', 'matching source notation stays atomic')
require(authored_body['expr']['equation']['rhs']['tex'] == authored,
        'displayed equation RHS retains the exact authored notation')
print(f'Captured predicate export: {checks} assertions PASS')
