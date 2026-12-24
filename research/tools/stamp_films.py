#!/usr/bin/env python3
"""Put the films on the pages without a full build: writes the same tags as library_pages.py and refreshes the
version stamps of the shared files. Run after adding or changing a film, the kit, play.js, play.css or workspace.js."""
import re
from hashlib import sha256
from pathlib import Path
from library_pages import OVERVIEW_FILMS
ROOT = Path(__file__).resolve().parents[2]
ref = lambda n: '/assets/'+n+'?v='+sha256((ROOT/'assets'/n).read_bytes()).hexdigest()[:12]
SHARED = ['workspace.css','welcome.css','library-nav.css','library.css','discovery.css','discovery.js','library-nav.js','lean/catalog.js','problems.js','welcome.js','workspace.js']
REFS = {n: ref(n) for n in SHARED}
pages = changed = 0
for f in sorted(ROOT.rglob('*.html')):
    if '.git' in f.parts or 'preview' in f.parts: continue
    t = f.read_text(encoding='utf-8')
    u = re.sub(r'(?<=")/assets/([\w./-]+)\?v=\w{12}(?=")', lambda m: REFS.get(m[1], m[0]), t)
    home = f == ROOT/'index.html'; own = 'films/'+f.stem+'.js'
    if home or f.parent == ROOT/'problems' and f.name != 'index.html':
        names = ['films/'+n+'.js' for n in OVERVIEW_FILMS]+['play.js'] if home else [own] if (ROOT/'assets'/own).exists() else []
        u = re.sub(r'<script src="/assets/(?:films/[\w-]+|play)\.js\?v=\w+" defer></script>\n', '', u)
        u = re.sub(r'<link rel="stylesheet" href="/assets/play\.css\?v=\w+">\n', '', u)
        if names:
            i = u.index('\n', u.rindex('<link rel="stylesheet"'))+1
            tags = '<link rel="stylesheet" href="'+ref('play.css')+'">\n'+''.join(f'<script src="{ref(n)}" defer></script>\n' for n in ['films/kit.js']+names)
            u = u[:i]+tags+u[i:]; pages += 1
    if u != t: f.write_text(u, encoding='utf-8'); changed += 1
print(pages, 'pages with films,', changed, 'files changed')
