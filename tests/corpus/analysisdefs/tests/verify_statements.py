"""Kernel-check that native local bindings preserve the three reference statements."""
import os
from pathlib import Path
import subprocess
import tempfile

from pinned_reference import load_reference, theorem_signatures

HERE = Path(__file__).resolve().parents[1]
ROOT = HERE.parents[1]


def verify():
    reference = load_reference()
    annotated = (HERE/'examples/CKN.lean').read_text()
    signatures = theorem_signatures(reference)
    references = '\n'.join('axiom reference_' + name + signature for name, signature in signatures)
    checks = []
    for name, _ in signatures:
        checks.append(f'''
run_elab do
  let actual ← Lean.getConstInfo ``{name}
  let reference ← Lean.getConstInfo ``reference_{name}
  let type ← Lean.Meta.mkEq actual.type reference.type
  let value ← Lean.Meta.mkEqRefl actual.type
  Lean.addDecl (.thmDecl {{
    name := `CKNChallenge.verified_{name}
    levelParams := actual.levelParams
    type := type
    value := value
  }})
''')
    source = annotated[:annotated.index('end CKNChallenge')] + references + '\n' + ''.join(checks)
    source += '''
example (g : ℝ³ × ℝ → ℝ) (z : ℝ³ × ℝ) :
    Δₓ g z = Laplacian.laplacian (fun x : ℝ³ => g (x, z.2)) z.1 := rfl
example (g : ℝ³ × ℝ → ℝ³) (z : ℝ³ × ℝ) :
    Δₓ g z = Laplacian.laplacian (fun x : ℝ³ => g (x, z.2)) z.1 := rfl
'''
    source += '\nend CKNChallenge\n'
    env = os.environ.copy()
    env['LEAN_PATH'] = str(ROOT/'.lake/build/leanprint') + os.pathsep + env.get('LEAN_PATH', '')
    # Only a tiny source file: reuse the persistent dependency and build trees.
    with tempfile.TemporaryDirectory(prefix='leanprint-check-') as td:
        path = Path(td)/'VerifyStatements.lean'
        path.write_text(source)
        result = subprocess.run(['lake', 'env', 'lean', str(path)], cwd=ROOT, env=env,
                                text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        if result.returncode or 'PANIC' in result.stdout:
            raise RuntimeError(result.stdout)
    print(f'Kernel-checked equality of {len(signatures)} original and annotated theorem types.')
    return len(signatures)


if __name__ == '__main__':
    verify()
