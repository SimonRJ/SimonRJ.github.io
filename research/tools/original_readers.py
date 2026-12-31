"""Build the original solution readers: our own explanations of papers that cannot be reproduced.

Each reader is one text file, research/tools/originals/<slug>.txt, plus its pictures in
assets/papers/<slug>-viz.js. Run  python3 research/tools/original_readers.py [slug ...]

@key value          page details: title, tile, kicker, lede, by, paper, source, pdf, scope, video,
                    skip (shared activities that this reader does not need),
                    own (yes when the paper is by the author of this library)
                    full (yes when the page holds the whole text of the paper)
@sym TeX | meaning  one line of the symbol list
# Heading | note    a section. The short text after the bar goes in the contents strip
## Heading          a subsection
[[1]] text          an entry of the list of references
:: Theorem 1 (Name) | paper: Theorem 3.1 | status: full
                    a statement or proof, closed by a line holding only ::
$$ ... $$           a formula on its own lines
- item              a list. 1. item gives a numbered list
| a | b |           a table. The first row is the heading
!name | caption     a picture from the reader's viz file, or !video for our short film
? head | say | why | viz       the explanation for the block just above
~ words | head | say | why     the explanation for the sentence with those words
Write $...$ for maths, *italic*, **bold** and [text](address).
status is full (proved on the page), outline (main steps only) or quoted (relies on a reference).
"""
from hashlib import sha256
from html import escape
from pathlib import Path
import json, re, subprocess, sys

ROOT = Path(__file__).resolve().parents[2]
SRC = ROOT/'research/tools/originals'
STATUS = {'full': 'Proved in full below', 'outline': 'Main steps only', 'quoted': 'Quoted from other work', 'later': 'Proved further down the page', 'open': 'Open question', 'check': 'Checked by computer'}
# Names that a paper would print: credits and standard theorems.
CREDIT = re.compile(r"’s? |, \d{4}| and [A-Z]|^(Berlekamp|McNulty|Bencs|Jacobi|Volume)$|[Tt]heorem|formula|rule for|binomial")
SHORT = {'quoted': 'quoted without proof', 'outline': 'proof sketched', 'later': 'proved in a later section', 'open': 'open'}
PLAIN = re.compile(r'^(A formula|The formula|The product|The middle|Splitting|Cutting|Main theorem|Garvan’s equal|Haglund’s sum|Kostant’s sums|Brylawski|McMullen’s|Pieri rule for)')
KINDS = 'Construction|Problem|Theorem|Lemma|Proposition|Corollary|Definition|Example|Remark|Conjecture|Question|Proof|Algorithm|Fact|Claim'
MATH = re.compile(r'(?<!\\)\$((?:[^$\\]|\\.)+)\$')


def asset(name):
    return '../assets/'+name+'?v='+sha256((ROOT/'assets'/name).read_bytes()).hexdigest()[:10]


def esc(s):
    return escape(s, quote=False)


def cells(line):
    """Split on bars that stand between spaces and outside maths."""
    hold = []
    def keep(m):
        hold.append(m[0]); return '\x01%d\x01' % (len(hold)-1)
    parts = re.split(r'\s\|\s|\s\|$', MATH.sub(keep, line))
    return [re.sub('\x01(\\d+)\x01', lambda m: hold[int(m[1])], p).strip() for p in parts]


def columns(line):
    hold = []
    def keep(m):
        hold.append(m[0]); return '\x01%d\x01' % (len(hold)-1)
    return [re.sub('\x01(\\d+)\x01', lambda m: hold[int(m[1])], p).strip() for p in MATH.sub(keep, line.strip())[1:-1].split('|')]


def inline(s, maths=True):
    hold = []
    def keep(m):
        hold.append(m[0]); return '\x01%d\x01' % (len(hold)-1)
    s = esc(MATH.sub(keep, s))
    s = re.sub(r'\[([^\]]+)\]\((https?://[^)\s]+|#[\w-]+|\.\./[^)\s]+)\)', lambda m: '<a href="%s"%s>%s</a>' % (m[2], ' target="_blank" rel="noopener"' if m[2].startswith('http') else '', m[1]), s)
    s = re.sub(r'\*\*(.+?)\*\*', r'<strong>\1</strong>' if maths else r'<b>\1</b>', s)
    s = re.sub(r'(?<!\*)\*([^*\s][^*]*?)\*(?!\*)', r'<em>\1</em>', s)
    def put(m):
        t = hold[int(m[1])]
        return '<span class="math inline">\\('+esc(t[1:-1])+'\\)</span>' if maths else esc(t)
    if maths:  # Keep a comma or full stop on the same line as a short formula.
        s = re.sub('\x01(\\d+)\x01([,.;:!?)’]+)', lambda m: '<span class="nb">'+m[0]+'</span>' if len(hold[int(m[1])]) < 26 else m[0], s)
    return re.sub('\x01(\\d+)\x01', put, s)


def sentences(s):
    hold = []
    def keep(m):
        hold.append(m[0]); return '\x01%d\x01' % (len(hold)-1)
    parts = re.split(r'(?<=[.!?:])\s+(?=[A-Z“‘(\x01*\[])', MATH.sub(keep, s))
    return [re.sub('\x01(\\d+)\x01', lambda m: hold[int(m[1])], p) for p in parts]


class Reader:
    def __init__(self, slug):
        self.slug, self.meta, self.notes, self.sym, self.road, self.out = slug, {}, {}, [], [], []
        self.pics = {}
        self.figures, self.n, self.tex, self.words, self.heads = {}, 0, [], 0, {}
        self.lines = (SRC/(slug+'.txt')).read_text(encoding='utf-8').splitlines()
        self.i = 0

    def bad(self, what):
        raise SystemExit(f'{self.slug}.txt line {self.i+1}: {what}')

    def deepen(self, notes):
        """Add the graduate-level layer of research/tools/annotations/depth-*.txt."""
        here, rows = None, {}
        for f in sorted((ROOT/'research/tools/annotations').glob('depth-*.txt')):
            for l in f.read_text(encoding='utf-8').splitlines():
                if l.startswith('= '): here = l[2:].strip()
                elif here == self.slug and ' :: ' in l and l[0] != '#': rows.update([l.split(' :: ', 1)])
        for place, text in rows.items():
            key = 'front' if place == 'front' else self.heads.get(place)
            if key not in notes: raise SystemExit(f'{self.slug}: no statement {place}')
            self.tex += MATH.findall(text); notes[key]['deep'] = inline(text, False)

    def note(self, key, kind, row, default=None):
        row = (cells(row)+['']*4)[:4]
        if not row[0] or not row[1]:
            self.bad('a note needs a heading and an explanation')
        self.tex += [m for r in row[:3] for m in MATH.findall(r)]
        n = dict(kind=kind, head=inline(row[0], False), say=inline(row[1], False))
        if row[2]: n['why'] = inline(row[2], False)
        if row[3]:
            n['viz'] = row[3]; self.figures.setdefault(row[3], key)
        self.notes[key] = n

    def scratch(self, row):
        """Read a note without attaching it to a place."""
        self.note('_', 'Picture', row)
        return self.notes.pop('_')

    def peek(self):
        """Notes that belong to the block just read."""
        whole, parts = None, []
        while self.i < len(self.lines):
            l = self.lines[self.i]
            if l.startswith('? '): whole = l[2:]
            elif l.startswith('~ '): parts.append(cells(l[2:]))
            else: break
            self.i += 1
        return whole, parts

    def new(self, tag='p'):
        self.n += 1
        return f'{tag}{self.n}'

    def text(self, body, parts, kind):
        """Inline text whose annotated sentences become their own regions."""
        self.tex += MATH.findall(body)
        self.words += len(re.findall(r"[A-Za-z’']+", MATH.sub(' x ', body)))
        out, used = [], set()
        for s in sentences(body):
            hit = next((j for j, p in enumerate(parts) if j not in used and p[0] in s), None)
            html = inline(s)
            if hit is None:
                out.append(html); continue
            used.add(hit)
            key = self.new('q')
            self.note(key, kind, ' | '.join(parts[hit][1:]))
            out.append(f'<span class="r" data-r="{key}">{html}</span>')
        if len(used) != len(parts):
            self.bad('no sentence holds: '+'; '.join(p[0] for j, p in enumerate(parts) if j not in used))
        return ' '.join(out)

    def wrap(self, tag, cls, html, whole, kind, prefix='p', attrs=''):
        if whole:
            key = self.new(prefix)
            self.note(key, kind, whole)
            return f'<{tag} class="{(cls+" r").strip()}" data-r="{key}"{attrs}>{html}</{tag}>'
        return f'<{tag}{" class="+chr(34)+cls+chr(34) if cls else ""}{attrs}>{html}</{tag}>'

    def blocks(self, end=None, kind='Text'):
        out = []
        while self.i < len(self.lines):
            l = self.lines[self.i].rstrip()
            if l == '::':
                if end is None: self.bad('stray ::')
                self.i += 1; return out
            if not l or l.startswith('%'):
                self.i += 1; continue
            if l.startswith('@'):
                k, v = l[1:].split(' ', 1); self.i += 1
                if k == 'sym': self.sym.append(cells(v))
                else: self.meta[k] = v.strip()
            elif l.startswith('# '):
                if end: self.bad('section inside a block')
                row = cells(l[2:]); self.i += 1
                whole, _ = self.peek()
                if not whole: self.bad('a section needs a note')
                key = f's{len(self.road)+1}'
                self.note(key, 'Section', whole)
                self.road.append([key, re.sub(r'^\d+\.\s*', '', row[0]), row[1] if len(row) > 1 else ''])
                if self.road[1:]: out.append('</section>')
                out.append(f'<section class="osec"><h2 class="r" data-r="{key}" id="sec{len(self.road)}">{inline(row[0])}</h2>')
            elif l.startswith('## '):
                row = cells(l[3:]); self.i += 1
                whole, _ = self.peek()
                if not whole: self.bad('a subsection needs a note')
                key = self.new('h'); self.note(key, 'Section', whole)
                out.append(f'<h3 class="r" data-r="{key}">{inline(row[0])}</h3>')
            elif l.startswith('[['):
                n, t = re.match(r'\[\[(\d+)\]\] (.*)', l).groups(); self.i += 1
                self.tex += MATH.findall(t)
                out.append(f'<p class="references" id="ref{n}">[{n}] {inline(t)}</p>')
            elif l.startswith(':: '):
                row = cells(l[3:]); self.i += 1
                k = re.match(KINDS, row[0])
                if not k: self.bad('unknown statement type '+row[0])
                info = dict(x.split(': ', 1) for x in row[1:])
                whole, _ = self.peek()
                if not whole: self.bad('a statement needs a note')
                key = self.new('t'); self.note(key, k[0], whole)
                self.heads.setdefault(' '.join(row[0].split()[:2]), key)
                inner = self.blocks(end=True, kind=k[0])
                # Where to find the result, and how much of it is proved here, goes into the note.
                more, st = [], info.get('status')
                if 'paper' in info: more.append('In the paper: '+esc(info['paper'])+'.')
                if st and not (st == 'full' and k[0] in ('Proof', 'Example', 'Remark')): more.append(STATUS[st]+'.')
                if more: self.notes[key]['note'] = ' '.join(more)
                name, mark, said = row[0].split(' = ')[-1], [], ''   # Proof = the words that the paper prints
                m = re.match(r'(.*?) \((.*)\)$', name) if ' = ' not in row[0] else None
                if m:
                    name = m[1]
                    if k[0] == 'Proof' or CREDIT.search(m[2]) and not PLAIN.search(m[2]): mark.append(inline(m[2]))
                if st in SHORT and k[0] != 'Proof': mark.append(SHORT[st])
                if st == 'outline' and k[0] == 'Proof': name = name.replace('Proof', 'Sketch of proof', 1); mark = []
                if mark: said = ' <span class="oname">('+'; '.join(mark)+')</span>'
                proof = k[0] == 'Proof'
                head = f'<em class="ohead">{inline(name)}.</em> ' if proof else f'<strong class="ohead">{inline(name)}</strong>{said}<strong>.</strong> '
                if proof and st != 'outline': inner.append('<p class="qed">□</p>')
                inner = ''.join(inner)
                first = re.match(r'<p(?: [^>]*)?>', inner)
                inner = inner[:first.end()]+head+inner[first.end():] if first and 'class="qed"' not in first[0] else f'<p>{head}</p>'+inner
                roman = '' if proof or k[0] in ('Example', 'Remark', 'Definition') else ' ltx_plain'
                out.append(f'<div class="{"oproof" if proof else "othm o-"+k[0].lower()}{roman} r" data-r="{key}">{inner}</div>')
            elif l.startswith('$$'):
                body = l[2:]
                while not body.rstrip().endswith('$$'):
                    self.i += 1
                    if self.i >= len(self.lines): self.bad('unclosed formula')
                    body += '\n'+self.lines[self.i]
                self.i += 1
                body = body.rstrip()[:-2].strip(); self.tex.append('\\displaystyle '+body)
                whole, _ = self.peek()
                out.append(self.wrap('div', 'odisplay', '<span class="math display">\\['+esc(body)+'\\]</span>', whole, 'Formula', 'f'))
            elif l.startswith('!'):
                row = cells(l[1:]); self.i += 1
                whole, _ = self.peek()
                name = row[0]
                if len(row) < 2 or not whole: self.bad('a picture needs a caption and a note')
                self.tex += MATH.findall(row[1])
                if name == 'video':
                    film = self.meta['video']
                    if not (ROOT/f'problems/videos/{film}.mp4').is_file(): self.bad('no film '+film)
                # The paper column holds text and formulas only. The picture goes to the note of the
                # nearest passage above it that has none, and opens in the right-hand panel.
                x = self.scratch(whole)
                name = 'film' if name == 'video' else name
                home = next((k for k in reversed(list(self.notes)) if k[0] != 'q' and 'viz' not in self.notes[k]), None)
                if home is None: self.bad('no passage for the picture '+name)
                self.notes[home]['viz'] = name; self.figures.setdefault(name, home)
                self.pics[name] = dict(head=x['head'], cap=inline(row[1], False), say=x['say'])
            elif re.match(r'(- |\d+\. )', l):
                tag, items = 'ul' if l[0] == '-' else 'ol', []
                while self.i < len(self.lines) and (m := re.match(r'(?:- |\d+\. )(.*)', self.lines[self.i])):
                    self.i += 1
                    whole, parts = self.peek()
                    items.append(self.wrap('li', '', self.text(m[1], parts, kind), whole, kind))
                out.append(f'<{tag}>{"".join(items)}</{tag}>')
            elif l.startswith('| '):
                # A note after some of the rows belongs to those rows; the table goes on after it.
                chunks, width = [], len(columns(l))
                while self.i < len(self.lines) and self.lines[self.i].startswith('| ') and len(columns(self.lines[self.i])) == width:
                    rows = []
                    while self.i < len(self.lines) and self.lines[self.i].startswith('| '):
                        rows.append(columns(self.lines[self.i])); self.i += 1
                    if len({len(r) for r in rows}) != 1: self.bad('uneven table')
                    whole, _ = self.peek(); chunks.append((rows, whole))
                self.tex += [m for rows, _ in chunks for r in rows for c in r for m in MATH.findall(c)]
                line, first = lambda r, tag, extra='': f'<tr{extra}>'+''.join(f'<{tag}>{inline(c)}</{tag}>' for c in r)+'</tr>', True
                if len(chunks) == 1:
                    rows, whole = chunks[0]
                    out.append(self.wrap('div', 'otable', '<table>'+''.join(line(r, 'td' if j else 'th') for j, r in enumerate(rows))+'</table>', whole, 'Table', 'b'))
                else:
                    body = ''
                    for rows, whole in chunks:
                        extra = ''
                        if whole:
                            key = self.new('b'); self.note(key, 'Table', whole); extra = f' class="r" data-r="{key}"'
                        inner = ''
                        for r in rows: inner += line(r, 'th' if first else 'td', '' if len(rows) > 1 else extra); first = False
                        body += f'<tbody{extra}>{inner}</tbody>' if len(rows) > 1 else inner
                    out.append(f'<div class="otable"><table>{body}</table></div>')
            else:
                body = [l]; self.i += 1
                while self.i < len(self.lines) and self.lines[self.i].strip() and not re.match(r'(\[\[|##? |[?~!#%@|] |::|\$\$|- |\d+\. |!)', self.lines[self.i]):
                    body.append(self.lines[self.i].rstrip()); self.i += 1
                whole, parts = self.peek()
                if not whole and not parts: self.bad('a paragraph needs a note')
                out.append(self.wrap('p', '', self.text(' '.join(body), parts, kind), whole, kind))
        if end: self.bad('statement not closed')
        return out

    def page(self):
        body = ''.join(self.blocks())+'</section>'
        m, slug = self.meta, self.slug
        pid = slug.upper() if not slug.startswith(('stanley', 'other')) else slug.capitalize()
        front = dict(kind='Front page', head='How to use this page', say=inline(m['lede'], False)+' Tap any sentence, formula or box for a plain explanation.', why=inline(m['scope'], False))
        notes = {'front': front, 'title': dict(kind='Title', head=inline(m['title'], False), say=inline(m['lede'], False)),
                 'authors': dict(kind='Credit', head='Whose work is this?', say=inline(m['paper'], False)+('. Simon Watts also runs this library, so this page explains the author’s own work.' if m.get('own') else '. The results belong to the authors. The words, pictures and order of explanation on this page are ours.'))}
        notes.update(self.notes)
        # A symbol points at the first region that shows it.
        gloss = []
        for sym, desc, *_ in self.sym:
            at = re.search(r'data-r="(\w+)"(?:(?!data-r=)[\s\S])*?'+re.escape(esc(sym))+r'(?![a-zA-Z])', body)
            if not at: self.bad('symbol not used on the page: '+sym)
            gloss.append([sym, inline(desc, False), at[1]]); self.tex.append(sym)
        self.deepen(notes)
        if 'film' in self.pics: notes['front']['viz'] = notes['title']['viz'] = 'film'
        data = dict(id=slug, written=True, regions=True, source='', redirect={}, roadmap=[['front', 'Start here', 'The question']]+self.road,
                    glossary=gloss, x=notes, figures=self.figures, pics=self.pics, film=m.get('video', ''), skip=m.get('skip', '').split())
        viz = (ROOT/f'assets/papers/{slug}-viz.js').read_text(encoding='utf-8')
        for name in self.figures:
            if name != 'film' and not re.search(r"\(\s*'"+re.escape(name)+"'", viz): self.bad('no picture called '+name)
        payload = json.dumps(data, ensure_ascii=False, separators=(',', ':')).replace('<', r'\u003c')
        src, pdf, link = m['source'], m.get('pdf', m['source']), 'target="_blank" rel="noopener"'
        head = ''.join(f'<link rel="stylesheet" href="{asset(c)}">\n' for c in ('katex/katex.min.css', 'reader.css', 'formula.css', 'visual-guide.css', 'papers/native.css', 'papers/written.css'))
        # The shared activities, at the version that add_pictures.py uses.
        v = re.search(r"^V = '(\w+)'", (ROOT/'research/tools/add_pictures.py').read_text(encoding='utf-8'), re.M)[1]
        head += f'<link rel="stylesheet" href="../assets/papers/labs.css?v={v}">\n'+''.join(f'<script src="../assets/papers/{n}.js?v={v}" defer></script>\n' for n in ('labs', 'labs-plan', 'inline'))
        scripts = ''.join(f'<script src="{asset(s)}" defer></script>\n' for s in ('formula.js', 'papers/written.js', f'papers/{slug}-viz.js', 'visual-guide.js', 'katex/katex.min.js', 'katex/contrib/auto-render.min.js', 'papers/purify.min.js', 'papers/native.js'))
        plain = re.sub(r'[$*]', '', m['title'])
        formal = re.search(r'“(.*?)”', m['paper'])[1].rstrip(',')
        self.tex += MATH.findall(m['abstract'])
        html = f'''<!doctype html>
<html lang="en-AU"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1">
<title>{esc(plain)} · {pid} explained</title>
<meta name="description" content="{escape(re.sub(r'[$*]', '', m['lede']))}">
<meta name="theme-color" content="#ffffff">
<link rel="icon" href="../assets/icon.svg" type="image/svg+xml">
<link rel="preload" href="../assets/fonts/bricolage-latin.woff2" as="font" type="font/woff2" crossorigin>
<link rel="preload" href="../assets/fonts/inter-latin.woff2" as="font" type="font/woff2" crossorigin>
{head}{scripts}</head>
<body class="long written">
<a class="skip" href="#paper">Skip to the explanation</a>
<header class="top">
 <a class="brand" href="../problems/{slug.rstrip('b')}.html"><img src="../assets/logo.svg" alt="Combinatorics Library" width="163" height="30"></a>
 <span class="crumb">{pid} · {"Research paper" if slug.startswith("other") else "Solution"}, explained</span>
</header>

<section class="intro">
 <p class="kicker">{esc(m['kicker'])}</p>
 <h1>{inline(m['title'], False)}</h1>
 <p class="lede">{re.sub(r'[$]([^$]+)[$]', r'<var>\1</var>', inline(m['lede'], False))}</p>
 <div class="tools">
  <button disabled class="btn primary" id="start">Walk me through it</button>
  <button disabled class="btn" id="labels" aria-pressed="false">Show the parts</button>
  <button disabled class="btn" id="glossBtn" aria-expanded="false" aria-controls="gloss">Symbols</button>
  <select disabled aria-label="Jump to illustration" class="btn" id="figures"><option value="">Illustrations</option></select>
  <a {link} href="{src}">Read the paper ↗</a>
 </div>
 <nav class="roadmap" aria-label="How the explanation is built" id="roadmap"></nav>
 <div class="progress" aria-live="polite"><span class="bar"><i id="pbar"></i></span><span id="ptext">0 of 0 parts explored</span></div>
</section>

<aside class="gloss" id="gloss" hidden aria-label="Symbols used on this page"><div class="gloss-in" id="glossList"></div></aside>

<div class="reader">
 <article class="sheet" id="paper" tabindex="-1">
  <p class="copynote">{('The full text of '+inline(m['paper'], False)+'. The author of the paper also runs this library. Line breaks and page breaks differ from the PDF, and the drawings of the paper are replaced by pictures that you can play with. The explanations are not part of the paper.') if m.get('full') else ('A guide to '+inline(m['paper'], False)+'. The author of the paper also runs this library.') if m.get('own') else ('An independent explanation written by this library. It explains the results of '+inline(m['paper'], False)+'. It does not reproduce the paper, whose authors have not reviewed or endorsed this page.')} {'Compare it with' if m.get('full') else 'The notes beside the text say which result of the paper is meant. Compare them with'} <a href="{src}" {link}>the original ↗</a>.</p>
  <p id="loading" role="status">Preparing the explanation…</p>
  <div id="transcript"><h1 class="title">{esc(formal)}</h1><p class="author">{esc(m['by'])}</p><p class="date">{esc(m['date']) if m.get('full') else 'An independent exposition by the OPAC and Stanley Problems library'}</p><section class="abstract"><h2 class="unnumbered" id="abstract">Abstract</h2><p>{inline(m['abstract'])}</p></section><div class="tp-foot"><div>{inline(m['scope'])}</div></div>{body}{'' if m.get('full') else f'<section class="osec"><h2 class="unnumbered">Reference</h2><p>[1] {inline(m["paper"])}. <a {link} href="{src}">Original paper</a>.</p></section>'}</div>
 </article>
 <aside class="panel" id="panel" aria-label="Explanation" aria-live="polite"><div class="panel-in" id="panelIn"></div></aside>
</div>
<footer class="foot"><a href="../problems/{slug.rstrip('b')}.html#research">Back to {pid.rstrip('B').rstrip('b')}</a> · <a {link} href="{pdf}">Original paper ↗</a></footer>
<script id="paper-data" type="application/json">{payload}</script>
</body></html>
'''
        return html


def register(slug, m, pictures):
    """Keep the rights page and the problem tile in step with the reader."""
    pid, kind = slug.upper(), 'Full text by the author, with our notes' if m.get('full') else 'Our own explanation'
    page = ROOT/'rights/index.html'; t = page.read_text(encoding='utf-8')
    t, n = re.subn(r'(<article><a href="/read/%s\.html">[^<]*</a><div>)(?:Independent[^·]*|Our own explanation|Full text by[^·]*) ·' % slug, r'\1'+kind+' ·', t)
    if n != 1: raise SystemExit(slug+': no guide entry on the rights page')
    page.write_text(t, encoding='utf-8')
    title = re.sub(r'[$*]', '', m['title'])
    meta = f"{m['tile']} · "+(f'The full paper with a note for every sentence and formula, and {pictures} pictures and activities' if m.get('full') else f'Our own full explanation with {pictures} pictures and activities')
    old = []
    def update(tiles):
        for tile in tiles:
            for t in [tile]+tile.get('also', []):
                if t['href'] == f'read/{slug}.html':
                    old.append((t['title'], t.get('meta')))
                    t['title'] = title; t.pop('guide', None)
                    if 'meta' in t: t['meta'] = meta
    path = ROOT/'problems/materials.json'; data = json.loads(path.read_text(encoding='utf-8'))
    update(e['explained'] for e in data.values() if isinstance(e, dict) and 'explained' in e)
    path.write_text(json.dumps(data, ensure_ascii=False, indent=1)+'\n', encoding='utf-8')
    path = ROOT/'assets/problems.js'; before, rows = path.read_text(encoding='utf-8').split(' = ', 1); rows = json.loads(rows.strip().rstrip(';'))
    update(s for row in rows for s in row['slots'])
    path.write_text(before+' = '+json.dumps(rows, ensure_ascii=False, indent=0)+';\n', encoding='utf-8')
    page = ROOT/f"problems/{slug.rstrip('b')}.html"; t = page.read_text(encoding='utf-8')
    for was, about in old:
        if about: t = t.replace(f'</a> · {escape(about)}</p>', f'</a> · {escape(meta)}</p>')
        t = t.replace(escape(was), escape(title))
    page.write_text(t, encoding='utf-8')
    for notes in ROOT.glob(f'research/*/{slug}/README.md'):
        t = notes.read_text(encoding='utf-8')
        notes.write_text(re.sub(r'\[[^\]]*\](\(https://simonrj\.github\.io/read/%s\.html\))' % slug, lambda x: '['+title+']'+x[1], t), encoding='utf-8')


def main(slugs):
    slugs = slugs or sorted(p.stem for p in SRC.glob('*.txt'))
    tex = {}
    for slug in slugs:
        r = Reader(slug)
        (ROOT/'read'/(slug+'.html')).write_text(r.page(), encoding='utf-8')
        if (ROOT/f'research/tools/notes/{slug}.txt').is_file():
            import sentence_notes; sentence_notes.build(slug)
        tex[slug] = sorted(set(r.tex))
        regions = len(r.notes)
        register(slug, r.meta, len(set(r.figures)))
        print(f'{slug}: {r.words} words in the text, {regions} explained parts, {len(set(r.figures))} pictures, {len(r.tex)} formulas')
    done = subprocess.run(['node', str(ROOT/'research/tools/check_originals.js')], input=json.dumps(tex), text=True)
    sys.exit(done.returncode)


if __name__ == '__main__':
    main(sys.argv[1:])
