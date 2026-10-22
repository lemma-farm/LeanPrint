#!/usr/bin/env python3
"""Independent expectations for final-global structure field annotations."""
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
# Selection is not a style snapshot for a whole-document batch export.
assert field(early, 'Dxu')['nameTex'] == 'D_xu'
assert field(early, 'witness')['type']['tex'] == 'D_xu = D_xu'

child = by_title['After separate field annotation']
parent = child['parents'][0]
assert parent['componentsTex'] == '(D_xu)'
assert field(parent, 'Dxu')['nameTex'] == 'D_xu'

deferred = by_title['Owner selected after field annotation']
assert field(deferred, 'Dxv')['nameTex'] == 'D_xv'
assert field(deferred, 'witness')['type']['tex'] == 'D_xv = D_xv'

reselected = by_title['Explicitly reselected after annotation']
assert field(reselected, 'Dxu')['nameTex'] == 'D_xu'
assert field(reselected, 'witness')['type']['tex'] == 'D_xu = D_xu'
print('PASS: 9 field selection assertions across 4 selections')
