#!/usr/bin/env python3
"""Write assets/films/list.js, the list of all films, then put the films on the pages without a full build: the same
tags as library_pages.py, with fresh version stamps of the shared files.
Run after adding or changing a film, the kit, play.js, play.css or workspace.js, and when a problem's status changes."""
import csv, json, re
from hashlib import sha256
from pathlib import Path
from library_pages import films_for
from six_text import records as SIX
ROOT = Path(__file__).resolve().parents[2]
ref = lambda n: '/assets/'+n+'?v='+sha256((ROOT/'assets'/n).read_bytes()).hexdigest()[:12]
KIND = {'Solved': 'Solved or disproved', 'Solved, with a gap in the proof': 'Solved or disproved', 'Disproved': 'Solved or disproved', 'Open': 'Still open', 'Open · partial': 'Partly solved', 'Proof proposed': 'Proof not yet confirmed', 'Announced': 'Proof not yet confirmed'}
rows = []
for r in csv.DictReader((ROOT/'problems/register.csv').open(encoding='utf-8')):
    i = r['Problem'].lower(); f = ROOT/'assets/films'/(i+'.js')
    if f.exists():
        name = re.search(r"return \{name: '([^']+)'", f.read_text(encoding='utf-8'))
        rows.append({'id': i, 'source': r['Problem'], 'name': name[1], 'kind': KIND[r['Mathematical status']], 'file': ref('films/'+i+'.js')})
# Simon's Six: his own conjectures, SS-01 to SS-06, which are all open.
for k, r in enumerate(SIX, 1):
    i = f'ss-{k:02d}'; f = ROOT/'assets/films'/(i+'.js')
    if f.exists():
        rows.append({'id': i, 'source': i.upper(), 'name': re.search(r"return \{name: '([^']+)'", f.read_text(encoding='utf-8'))[1], 'kind': KIND['Open'], 'file': ref('films/'+i+'.js')})
(ROOT/'assets/films/list.js').write_text('// Written by research/tools/stamp_films.py. All the films, in the order of the register, then Simon’s Six.\nfilms.LIST = [\n'+',\n'.join(' '+json.dumps(r, ensure_ascii=False) for r in rows)+'\n];\n', encoding='utf-8')
SHARED = ['workspace.css','welcome.css','library-nav.css','library.css','discovery.css','list.css','discovery.js','library-nav.js','lean/catalog.js','problems.js','welcome.js','workspace.js']
REFS = {n: ref(n) for n in SHARED}
pages = changed = 0
for f in sorted(ROOT.rglob('*.html')):
    if '.git' in f.parts or 'preview' in f.parts: continue
    t = f.read_text(encoding='utf-8')
    u = re.sub(r'(?<=")/assets/([\w./-]+)\?v=\w{12}(?=")', lambda m: REFS.get(m[1], m[0]), t)
    home = f == ROOT/'index.html'
    if home or f.parent == ROOT/'problems' and f.name != 'index.html':
        names = films_for('home' if home else 'detail', f.stem)
        u = re.sub(r'<script src="/assets/(?:films/[\w-]+|play|katex/katex\.min|long/kit)\.js\?v=\w+" defer></script>\n', '', u)
        u = re.sub(r'<link rel="stylesheet" href="/assets/(?:play|katex/katex\.min|long/kit)\.css\?v=\w+">\n', '', u)
        if names:
            i = u.index('\n', u.rindex('<link rel="stylesheet"'))+1
            tags = ''.join(f'<link rel="stylesheet" href="{ref(n)}">\n' for n in [n for n in names if n.endswith('.css')]+['play.css'])+''.join(f'<script src="{ref(n)}" defer></script>\n' for n in names if n.endswith('.js'))
            u = u[:i]+tags+u[i:]; pages += 1
    if u != t: f.write_text(u, encoding='utf-8'); changed += 1
print(len(rows), 'films;', pages, 'pages with films;', changed, 'files changed')
