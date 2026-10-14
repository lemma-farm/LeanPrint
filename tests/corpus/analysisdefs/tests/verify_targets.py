"""Kernel-check notation-only target changes; report intentional API migrations separately."""

import argparse, json, re, subprocess, tempfile
from pathlib import Path
ROOT = Path(__file__).resolve().parents[3]
import os
os.chdir(ROOT)
sources = json.loads((Path(__file__).parent / "targets-baseline.json").read_text())
checker = "run_elab do\n  let env ← getEnv\n  let constants := env.constants.toList\n  let mut byUser : NameMap Name := {}\n  for (n, _) in constants do\n    byUser := byUser.insert (privateToUserName n) n\n  let mut rename : NameMap Name := {}\n  for (n, _) in constants do\n    let user := privateToUserName n\n    if (`Snapshot).isPrefixOf user then\n      if let some actual := byUser.find? (user.replacePrefix `Snapshot .anonymous) then\n        rename := rename.insert n actual\n  let mut checks := targetNames\n  for user in targetNames do\n    let some n := byUser.find? user | throwError \"Missing target {user}\"\n    if let some si := getStructureInfo? env n then\n      let .inductInfo ii ← getConstInfo n | throwError \"Expected structure\"\n      checks := checks ++ ii.ctors\n      logInfo m!\"Structure {user}: {si.fieldNames.size} fields preserved\"\n  let mut bodies := 0\n  for user in checks do\n    let some actualName := byUser.find? user | throwError \"Missing target {user}\"\n    let some snapshotName := byUser.find? (`Snapshot ++ user) | throwError \"Missing snapshot {user}\"\n    let actual ← getConstInfo actualName\n    let snapshot ← getConstInfo snapshotName\n    let normalize (e : Expr) := (e.instantiateLevelParams snapshot.levelParams\n        (actual.levelParams.map Level.param)).replace fun e =>\n      match e with\n      | .const n ls => (rename.find? n).map fun n' => mkConst n' ls\n      | _ => none\n    addDecl (.thmDecl {\n      name := `NotationPreservation.types ++ user\n      levelParams := actual.levelParams\n      type := ← mkEq actual.type (normalize snapshot.type)\n      value := ← mkEqRefl actual.type\n    })\n    if let .defnInfo ai := actual then\n      let .defnInfo si := snapshot | throwError \"Changed declaration kind {user}\"\n      addDecl (.thmDecl {\n        name := `NotationPreservation.bodies ++ user\n        levelParams := actual.levelParams\n        type := ← mkEq ai.value (normalize si.value)\n        value := ← mkEqRefl ai.value\n      })\n      bodies := bodies + 1\n  logInfo m!\"Kernel-checked {checks.length} declaration/constructor types and {bodies} definition bodies against the pre-edit sources.\""
parts = ['import AnalysisDefsTargets\nimport Lean\n']
names = []
api_migrations = {
    'AnalysisDefsTargets.KdV.h1Norm': 'replaced by the intrinsic library H¹ norm',
    'AnalysisDefsTargets.KdV.HasH1Regularity': 'continuity now uses the intrinsic H¹ norm',
    'AnalysisDefsTargets.KdV.IsMultiSolitonAt': 'asymptotics now use the intrinsic H¹ norm',
    'AnalysisDefsTargets.KdV.nonDispersiveSchwartzSolutionsAreMultiSolitons':
        'initial data use SchwartzFunctions membership instead of a bundled SchwartzMap',
}
for path, original in sources.items():
    code = re.sub(r'^import .*\n', '', original, flags=re.M)
    namespace = re.search(r'^namespace (\S+)', code, re.M).group(1)
    # Preserve the old snapshot verbatim. Mathematical API migrations are not
    # notation changes and cannot honestly be certified by reflexivity.
    names.extend(namespace + '.' + n for n in re.findall(r'^(?:private |noncomputable )?(?:def|abbrev|structure) (\w+)', code, re.M)
                 if namespace + '.' + n not in api_migrations)
    parts.append('section\nnamespace Snapshot\n' + code + '\n' + 'end\n' * len(re.findall(r'^noncomputable section', code, re.M)) + 'end Snapshot\nend\n')
parts.append('open Lean Meta Elab Command\n')
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('--only', action='append', help='Check only this fully qualified declaration (repeatable)')
args = parser.parse_args()
if not args.only:
    for declaration, reason in api_migrations.items():
        print(f'Outside notation-only comparison: {declaration}: {reason}', flush=True)
if args.only:
    unknown = set(args.only) - set(names)
    if unknown:
        parser.error('Unknown baseline declarations: ' + ', '.join(sorted(unknown)))
    names = [n for n in names if n in args.only]
parts.append('def targetNames : List Name := [' + ', '.join(chr(96)+n for n in names) + ']\n')
parts.append(checker)
with tempfile.TemporaryDirectory(prefix='analysisdefs-notation-check-') as td:
    source = Path(td)/'Preservation.lean'
    source.write_text('\n'.join(parts))
    result = subprocess.run(['lake','env','lean',str(source)],text=True,capture_output=True)
    print(result.stdout + result.stderr)
    if not result.returncode and not args.only:
        out=Path('output/notation')
        out.mkdir(parents=True,exist_ok=True)
        (out/'preservation.log').write_text(result.stdout + result.stderr)
    raise SystemExit(result.returncode)
