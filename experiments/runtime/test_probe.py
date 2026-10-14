"""Real-export smoke check with independent structural expectations."""
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile


HERE = Path(__file__).resolve().parent
LIVEVERSO = Path('/home/jaume/Projects/Research/ChatGPT/LiveVerso')


def run(*command, cwd=None, env=None):
    return subprocess.run(command, cwd=cwd, env=env, check=True, text=True,
                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT).stdout


def check():
    with tempfile.TemporaryDirectory(prefix='leanprint-runtime-') as directory:
        out = Path(directory)
        run(sys.executable, str(HERE / 'probe.py'), '--out', str(out))
        env = os.environ.copy()
        env['NODE_PATH'] = str(LIVEVERSO / 'node_modules')
        env['KATEX_CSS'] = str(LIVEVERSO / 'node_modules/katex/dist/katex.min.css')
        node = json.loads(run('node', str(HERE / 'probe.cjs'), str(out), env=env))
        run('pdflatex', '-interaction=nonstopmode', '-halt-on-error',
            '-output-directory', str(out), str(out / 'probe.tex'))
        data = json.loads((out / 'plan.json').read_text())
        body = data['declaration']['body']
        html = (out / 'probe.html').read_text()
        tex = (out / 'probe.tex').read_text()
        assert body['kind'] == 'group' and body['role'] == 'sequence'
        assert len(body['children']) == 3
        assert [c['kind'] for c in body['children']] == ['formula', 'formula', 'scope']
        assert body['children'][2]['bindings'][0]['id'] == '_uniq.7426'
        assert html.count('class="logic-branch"') == tex.count('\\item') == 5
        assert node['branches'] == 5 and node['formulaCount'] >= 5
        assert (out / 'probe.pdf').exists()
        print(json.dumps({'pdfBytes': (out / 'probe.pdf').stat().st_size,
                          'htmlBytes': len(html), 'texBytes': len(tex), **node}))


if __name__ == '__main__':
    check()
