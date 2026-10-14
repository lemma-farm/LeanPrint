#!/usr/bin/env python3
"""Source-backed CKN inherited-record view, independent of pretty-output snapshots."""
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / 'python'))
from leanprint.render_tex import declarations_of

if len(sys.argv) not in (1, 3):
    raise SystemExit('Usage: verify_ckn_inheritance.py [PLAN_JSON LEGACY_JSON]')
plan_path = Path(sys.argv[1]) if len(sys.argv) == 3 else ROOT / 'output/targets/ckn-expressions/plan.json'
legacy_path = Path(sys.argv[2]) if len(sys.argv) == 3 else ROOT / 'output/targets/ckn-expressions/legacy.json'
plan = json.loads(plan_path.read_text())
legacy = json.loads(legacy_path.read_text())
frozen = json.loads((ROOT / 'tests/corpus/golden/analysisdefs/output/pdf/ckn-expressions.json').read_text())
name = 'CKNChallenge.LocalWeakNSESolution'
parent_name = 'CKNChallenge.NSEData'
decl = next(d for d in declarations_of(plan) if d['id'] == name)
old = next(d for d in frozen['declarations'] if d['name'] == name)
new = next(d for d in legacy['declarations'] if d['name'] == name)
logical = decl['logicalEvidence']
raw = logical['evidence']
checks = []


def check(condition, description):
    assert condition, description
    checks.append(description)


def walk(value):
    if isinstance(value, dict):
        yield value
        for key, child in value.items():
            if key not in {'logical', 'logicalPresentation', 'fragments'}:
                yield from walk(child)
    elif isinstance(value, list):
        for child in value:
            yield from walk(child)


def refs(value):
    return {ref for node in walk(value) for ref in node.get('references', [])}


context = {binding['name']: binding['id'] for binding in logical['context']}
check(set(context) == {'Ω', 'I', 'q'}, 'all three source parameters remain distinct')
check(len(set(context.values())) == 3, 'parameter identities do not collide')
fields = logical['fields']
check([f['name'] for f in fields] == ['toNSEData', 'energyRegularity', 'equations', 'energyInequality'],
      'complete original child constructor telescope remains in logical evidence')
receiver = fields[0]['binderId']
check(bool(receiver) and receiver not in context.values(), 'parent receiver retains its own identity')
check(fields[0]['parent'] and not fields[0]['isProp'], 'receiver remains a data field, not a proof')
check(raw['fields'][0]['id'] == receiver, 'raw source telescope and canonical receiver identity agree')
check(all(f['binderId'] for f in fields) and len({f['binderId'] for f in fields}) == 4,
      'all original constructor fields retain distinct local identities')
check(len(logical['parents']) == len(decl['parents']) == 1, 'exactly the source-declared parent remains')
parent = logical['parents'][0]
check(parent['name'] == parent_name, 'parent constructor owner remains NSEData')
expected = ['isOpenSpace', 'isOpenTime', 'ordConnectedTime', 'u', 'Dxu', 'p', 'f', 'weakDerivative']
check([f['name'] for f in parent['fields']] == expected, 'all eight inherited fields retain source order')
check([f['isProp'] for f in parent['fields']] == [True, True, True, False, False, False, False, True],
      'all four inherited proof conditions and four data components survive')
check([f['id'] for f in parent['fields']] == [parent_name + '.' + field for field in expected],
      'inherited fields retain exact projection declaration identities')
check(all(f['binderId'] is None and f['sources'] == [] for f in parent['fields']),
      'inherited projections do not invent component or proof free variables')
check(parent['components']['tex'] == '(u,D_xu,p,f)', 'tuple is exactly the four non-proof components')
check(refs(parent['type']) == {context['Ω'], context['I']}, 'parent type retains both domain parameters')
raw_parent = raw['parents'][0]
check(raw_parent['type']['fn']['name'] == parent_name, 'raw parent type routes to the same constructor')
check([a['expr']['id'] for a in raw_parent['type']['args']] == [context['Ω'], context['I']],
      'raw parent constructor arguments preserve Ω then I')
for index, dependencies in [(0, {'Ω'}), (1, {'I'}), (2, {'I'})]:
    check(refs(parent['fields'][index]['type']) == {context[key] for key in dependencies},
          expected[index] + ': exact parameter dependencies survive')
weak = raw_parent['fields'][-1]['type']
for projection in ['u', 'Dxu']:
    applications = [n for n in walk(weak) if n.get('kind') == 'app' and
                    n.get('fn', {}).get('name') == parent_name + '.' + projection]
    check(len(applications) == 1, 'weak derivative retains one ' + projection + ' projection route')
    check([a['expr'].get('id') for a in applications[0]['args'][:3]] ==
          [context['Ω'], context['I'], receiver],
          projection + ': projection uses the original parent receiver and both parameters')
for field in fields[1:]:
    check(receiver in refs(field['type']), field['name'] + ': condition refers to original receiver')
    check(field['binderId'] not in refs(field['type']), field['name'] + ': no free self-proof reference')
for field_name in ['equations', 'energyInequality']:
    field = next(f for f in fields if f['name'] == field_name)
    check(refs(field['type']) == {receiver, context['Ω'], context['I']},
          field_name + ': exact receiver and implicit domain dependencies')
check(context['q'] in refs(fields[1]['type']), 'energy condition retains exponent parameter q')

# Approve only this field quartet and these exact source-backed substitutions.
for before, after in zip(old['fields'], new['fields']):
    check(before['name'] == after['name'], 'field inventory unchanged: ' + before['name'])
    for surface in ['nameTex', 'bindingTex', 'type']:
        left = before[surface]['tex'] if surface == 'type' else before[surface]
        right = after[surface]['tex'] if surface == 'type' else after[surface]
        expected_tex = left.replace(r'\mathit{toNSEData}', '(u,D_xu,p,f)').replace(
            r'\mathsf{Data}(\Omega, I)', r'\mathsf{Data}(\Omega,\allowbreak I)')
        check(right == expected_tex, before['name'] + '.' + surface + ': exact reviewed delta only')
check(len(old['fields']) == len(new['fields']) == 4, 'no extra or omitted displayed constructor field')
print(json.dumps({'passed': len(checks), 'declaration': name, 'contractVersion': plan['contractVersion']}))
