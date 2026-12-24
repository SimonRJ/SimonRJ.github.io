#!/usr/bin/env python3
"""Give the shared reader files the version of their contents, on every page that uses them.
Run after changing native.js, native.css, published.css, reader.js, reader.css, inline.js or labs files."""
import re
from hashlib import sha256
from pathlib import Path
ROOT = Path(__file__).resolve().parents[2]
h = lambda n: sha256((ROOT/'assets'/n).read_bytes()).hexdigest()[:10]
def stamp(t, names):
    for n in names: t = re.sub(r'(assets/'+re.escape(n)+r')\?v=\w+', lambda m: m[1]+'?v='+h(n), t)
    return t
native = ROOT/'assets/papers/native.js'
native.write_text(stamp(native.read_text(), ['reader.js']))
NAMES = ['reader.js', 'reader.css', 'visual-guide.js', 'papers/study.js', 'papers/guides.css', 'papers/guides.js', 'papers/clips.js', 'papers/native.js', 'papers/native.css', 'papers/published.css', 'papers/inline.js', 'papers/labs.js', 'papers/labs-plan.js', 'papers/labs.css', 'papers/sentences.js', 'formula.js']
# These paper scripts take part too: their pages used to carry a date.
NAMES += ['papers/'+x for x in ('opac-038.js', 'opac-038-viz.js', 'other-14-viz.js', 'other-17-viz.js', 'other-18-viz.js', 'stanley-19b-viz.js', 'stanley-22-viz.js')]
# Every paper's own picture, film and maths files as well, so a changed file is never served from an old copy.
NAMES += sorted({'papers/'+x.name for x in (ROOT/'assets/papers').glob('*-*.js')} - set(NAMES))
n = 0
for f in (ROOT/'read').glob('*.html'):
    t = f.read_text(); u = stamp(t, NAMES)
    if u != t: f.write_text(u); n += 1
print(n, 'pages stamped')
