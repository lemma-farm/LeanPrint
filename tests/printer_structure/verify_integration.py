#!/usr/bin/env python3
"""Independent expectations for the source-to-plan printer fixture."""
import json
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / 'python'))
from leanprint.render_tex import declarations_of

plan = json.loads((ROOT / 'output/acceptance/printer-integration-plan.json').read_text())
declarations = {d['id'].split('.')[-1]: d for d in declarations_of(plan)}
checks = []

def require(condition, label):
    if not condition:
        raise AssertionError(label)
    checks.append(label)

def walk(value):
    if isinstance(value, dict):
        yield value
        for key, child in value.items():
            if key not in {'evidence', 'logicalEvidence', 'originalBinding', 'sources'}:
                yield from walk(child)
    elif isinstance(value, list):
        for child in value:
            yield from walk(child)

def visible(name):
    d = declarations[name]
    return list(walk([d.get('displayBody'), d.get('contextRows'), d.get('fields')]))

def references(nodes):
    return [n['target'] for n in nodes if n.get('kind') == 'reference']

def local_ids(nodes):
    return {t['bindingId'] for t in references(nodes) if t.get('bindingId')}

def plain(fragment):
    if fragment['kind'] in ('text', 'fallback'):
        return fragment['tex']
    return ''.join(map(plain, fragment.get('children', [])))

consts = references(visible('constants'))
left = [t for t in consts if t.get('declaration') == 'PrinterIntegration.leftX']
right = [t for t in consts if t.get('declaration') == 'PrinterIntegration.rightX']
require(bool(left and right), 'same-spelled constants retain their actual declarations')
require(left[0]['id'] != right[0]['id'], 'same-spelled constants have distinct targets')
constant_body = declarations['constants']['displayBody']
require(any(n.get('tex') == 'x = x' for n in walk(constant_body)), 'constant typography remains x = x')

repeated = references(visible('repeated'))
locals_repeated = [t for t in repeated if t.get('bindingId')]
require(len(locals_repeated) >= 3 and len({t['bindingId'] for t in locals_repeated}) == 1,
        'repeated binder introduction and uses share one binder identity')
require(len({t['id'] for t in locals_repeated}) == 1, 'repeated binder uses share one semantic target')
require(len(local_ids(visible('shadowed'))) == 2, 'shadowed local scopes retain two distinct binder identities')

literal_owners = []
def visit_owner(fragment, owner=None):
    kind = fragment.get('kind')
    if kind == 'reference':
        owner = fragment['target'].get('declaration')
    elif kind == 'group':
        owner = None
    if kind == 'text' and fragment.get('tex') == '0':
        literal_owners.append(owner)
    for child in fragment.get('children', []):
        visit_owner(child, owner)
for node in visible('literalBoundary'):
    if 'fragments' in node:
        for fragment in node['fragments']:
            visit_owner(fragment)
require(len(literal_owners) >= 2 and 'Eq' not in literal_owners,
        'literal ownership boundaries prevent equality hover from leaking onto zero')

pair = declarations['sumPair']
pair_body_ids = local_ids(list(walk(pair.get('displayBody'))))
pair_context_ids = local_ids(list(walk(pair.get('contextRows'))))
require(len(pair_body_ids) >= 2, 'destructured pair body retains component identities')
require(pair_body_ids <= pair_context_ids,
        'destructured parameter presentation retains the same component targets as the body')

triple = declarations['sumTriple']
triple_body_ids = local_ids(list(walk(triple.get('displayBody'))))
triple_context_ids = local_ids(list(walk(triple.get('contextRows'))))
require(len(triple_body_ids) >= 3 and triple_body_ids <= triple_context_ids,
        'nested parameter patterns introduce and retain every actual component identity')

renamed = visible('renamed')
require(any(n.get('tex') == 'u = u' for n in renamed), 'declaration-local parameter spelling is applied')
require(len(local_ids(renamed)) == 1, 'renaming preserves a single binder identity across declaration and uses')

for name, expected in [('earlierRule', 'q = q'), ('laterRule', 'r = r'),
                       ('earlierAppRule', 'F(0) = 0'), ('laterAppRule', 'G(0) = 0')]:
    require(any(n.get('tex') == expected for n in visible(name)),
            f'{name}: declaration capture preserves the selected dispatcher environment')

for earlier, later, declaration in [
    ('earlierRule', 'laterRule', 'PrinterIntegration.phase'),
    ('earlierAppRule', 'laterAppRule', 'PrinterIntegration.phaseFn'),
]:
    early_ids = {t['id'] for t in references(visible(earlier)) if t.get('declaration') == declaration}
    late_ids = {t['id'] for t in references(visible(later)) if t.get('declaration') == declaration}
    require(bool(early_ids) and early_ids == late_ids,
            f'{declaration}: changed typography preserves the actual constant target')

for name in ('unsupported', 'groupedFallback', 'unknownBinder'):
    nodes = visible(name)
    require('\\LeanCode' in declarations[name]['htmlMacros'],
            f'{name}: generated-source macro travels with the declaration')
    require(any(n.get('leanFallback') is not None or n.get('kind') == 'fallback' for n in nodes),
            f'{name}: generated Lean fallback survives canonical planning')
    for n in nodes:
        if n.get('kind') == 'fallback':
            require(isinstance(n.get('generatedLean'), str), f'{name}: fallback retains generated Lean evidence')
            require(n['tex'].startswith('\\LeanCode{'), f'{name}: fallback has safe compositional typography')

formula_count = 0
for name in declarations:
    for n in visible(name):
        if 'fragments' in n and 'tex' in n and n['fragments']:
            require(''.join(map(plain, n['fragments'])) == n['tex'],
                    f'{name}: visible formula fragments reconstruct exact terminal TeX #{formula_count}')
            formula_count += 1
require(formula_count >= 10, 'checks cover actual rendered formula fragments')

require(plan['coverage']['accountingComplete'] and plan['coverage']['counts'] ==
        {'selected': 14, 'rendered': 11, 'fallback': 3, 'omitted': 0, 'unavailable': 0},
        'all selected declarations are accounted for, including grouped and binder fallback')

result = {'passed': len(checks), 'checks': checks, 'formulaCount': formula_count}
(ROOT / 'output/acceptance/printer-integration-results.json').write_text(json.dumps(result, indent=2) + '\n')
print(json.dumps({'passed': len(checks), 'formulaCount': formula_count}))
