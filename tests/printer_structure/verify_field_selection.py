#!/usr/bin/env python3
"""Independent expectations for structure field annotation selection timing."""
import json
from pathlib import Path

root = Path(__file__).resolve().parents[2]
path = root / 'output/acceptance/printer-field-selection.json'
entries = json.loads(path.read_text())['declarations']
by_title = {entry['title']: entry for entry in entries}
assert len(entries) == 4, len(entries)


def field(entry, name):
    return next(item for item in entry['fields'] if item['name'] == name)


early = by_title['Before separate field annotation']
assert field(early, 'Dxu')['nameTex'] == r'\mathit{Dxu}'
assert r'\mathit{Dxu}' in field(early, 'witness')['type']['tex']

child = by_title['After separate field annotation']
parent = child['parents'][0]
assert parent['componentsTex'] == '(D_xu)'
assert field(parent, 'Dxu')['nameTex'] == 'D_xu'

deferred = by_title['Owner selected after field annotation']
assert field(deferred, 'Dxv')['nameTex'] == 'D_xv'
assert 'D_xv' in field(deferred, 'witness')['type']['tex']

reselected = by_title['Explicitly reselected after annotation']
assert field(reselected, 'Dxu')['nameTex'] == 'D_xu'
assert 'D_xu' in field(reselected, 'witness')['type']['tex']
print('PASS: 9 field selection assertions across 4 selections')
