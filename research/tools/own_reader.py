"""Build a reader written by this library from one source file, research/tools/readers/<slug>.txt.

The file holds the text and the note for each sentence together:
## id | heading | short name | line for the roadmap      a section; the N line after it is the heading's note
P                      a new paragraph          [theorem Theorem 1 (name)] … [/]   a box
S sentence             F TeX of a display       N head | say | why | picture       + > ~ as in sentence_notes.py
The page frame (title, credits, symbols) is in <slug>.json beside it.

python3 research/tools/own_reader.py opac-001b
"""
import html, json, re, sys, unicodedata
from pathlib import Path
import sentence_notes
ROOT = Path(__file__).resolve().parents[2]
MATH = re.compile(r'\$((?:[^$\\]|\\.)+)\$')


def key(s):
    t = ''.join(c for c in unicodedata.normalize('NFKC', s).lower() if unicodedata.category(c)[0] in 'LN')
    h = 0x811c9dc5
    for u in memoryview(t.encode('utf-16-le')).cast('H'): h = ((h ^ u)*0x01000193) & 0xffffffff
    def b36(n):
        o = ''
        while n: n, r = divmod(n, 36); o = '0123456789abcdefghijklmnopqrstuvwxyz'[r]+o
        return o or '0'
    return b36(h)+b36(len(t.encode('utf-16-le'))//2)


def rich(s): return MATH.sub(lambda m: '<span class="math inline">\\('+m[1].replace('<', '\\lt ').replace('>', '\\gt ')+'\\)</span>', s)
def plain(s): return re.sub(r'<[^>]+>', '', MATH.sub(lambda m: ' '+m[1]+' ', s))


def build(slug):
    src = (ROOT/f'research/tools/readers/{slug}.txt').read_text(encoding='utf-8').splitlines()
    c = json.loads((ROOT/f'research/tools/readers/{slug}.json').read_text(encoding='utf-8'))
    body, notes, X, road, figs, n, sec, para, last = [], [], {}, [], {}, 0, None, None, None
    seen = {}
    def close():
        nonlocal para
        if para: body.append('<p class="r" data-r="%s">%s</p>' % (para[0], ' '.join(para[1]))); para = None
    def note(k, text): notes.append(f'= {k} | {text[:70]}')
    for l in src:
        if not l.strip(): continue
        if l.startswith('## '):
            close()
            if sec: body.append('</section>')
            sec, head, short, line = [x.strip() for x in l[3:].split(' | ')] if l.count(' | ') == 3 else [x.strip() for x in l[3:].split(' | ')]+['', '']
            last = (sec, 'Section'); note(key('block '+plain(head)), head)
            if sec == 'abstract': body.append('<section class="abstract"><h2 class="unnumbered r" data-r="abstract" id="abstract">Abstract</h2>')
            else: body.append(f'<section class="osec"><h2 class="r" data-r="{sec}" id="{sec}">{html.escape(head)}</h2>'); road.append([sec, short, line])
        elif l == 'P': close(); n += 1; para = [f'p{n}', []]
        elif l.startswith('S '):
            t = l[2:]; k = key(plain(t)); seen[k] = seen.get(k, 0)+1; note(k if seen[k] == 1 else f'{k}.{seen[k]}', t)
            if not para: n += 1; para = [f'p{n}', []]   # the text goes on after a display
            first = not para[1]; para[1].append(rich(t)); last = (para[0], 'Text') if first else None
        elif l.startswith('F '):
            close(); n += 1; t = l[2:]; note(key(plain('$'+t+'$')), t); last = (f'f{n}', 'Formula')
            body.append(f'<div class="odisplay r" data-r="f{n}"><span class="math display">\\[{t}\\]</span></div>')
        elif l == '[/]': close(); body.append('</div>')
        elif l.startswith('['):
            close(); n += 1; kind, name = l[1:-1].split(' ', 1)
            body.append(f'<div class="othm o-{kind} ltx_plain r" data-r="t{n}"><p class="ohead-line"><strong class="ohead">{name}</strong></p>'); X[f't{n}'] = {'kind': kind.capitalize(), 'head': name, 'say': c['boxes'].get(name, '')}
        elif l.startswith('N '):
            notes.append(l[2:]); cells = [x.strip() for x in l[2:].split(' | ')]
            if last:
                x = {'kind': last[1], 'head': cells[0], 'say': cells[1], 'why': cells[2]}
                v = cells[3].split('@')[0] if len(cells) > 3 else '-'
                if v != '-': x['viz'] = v
                X[last[0]] = x
            if len(cells) > 3 and cells[3] != '-': figs.setdefault(cells[3].split('@')[0], (last or [para[0] if para else sec])[0])
        elif l[:2] in ('+ ', '> ', '~ '): notes.append(l)
        else: raise SystemExit('bad line: '+l[:90])
    close(); body.append('</section>')
    r = '[1] '+plain(c['reference'].split(' <a')[0])
    note(key('block Reference'), 'block Reference'); notes.append('Where the original can be found | This page is our own explanation of the paper. | Read the original for the authors’ own wording and all details. | -')
    note(key(r), r); notes.append('The paper itself | '+c['credit']+' | It is the source of everything explained here, apart from the comparison in Section 12. | -')
    X['front'] = {'kind': 'Front page', 'head': 'How to use this page', **c['front']}
    X['title'] = {'kind': 'Title', 'head': c['name'], 'say': c['lede']}
    X['authors'] = {'kind': 'Credit', 'head': 'Whose work is this?', 'say': c['credit']}
    data = dict(id=slug, written=True, regions=True, source='', redirect={}, roadmap=[['front', 'Start here', 'The question']]+road[0:], glossary=c['glossary'], x=X, figures=figs, pics=c['pics'], film='', skip=c.get('skip', []))
    for a, b in zip(c['glossary'], range(99)):
        if len(a) == 2: a.append('p3')
    note_file = ROOT/f'research/tools/notes/{slug}.txt'
    note_file.write_text('\n'.join(['@s %s | %s' % tuple(s) for s in c['symbols']]+['@l %s | %s' % tuple(s) for s in c['letters']]+notes)+'\n', encoding='utf-8')
    page = ROOT/f'read/{slug}.html'
    t = page.read_text(encoding='utf-8') if page.is_file() else (ROOT/f"read/{c['frame']}.html").read_text(encoding='utf-8')
    if not page.is_file(): t = t.replace(c['frame']+'-viz.js', slug+'-viz.js').replace('notes/'+c['frame']+'.js', 'notes/'+slug+'.js')
    e = html.escape
    def sub(pat, new, flags=re.S):
        nonlocal t
        t, k = re.subn(pat, lambda m: new, t, count=1, flags=flags)
        if not k: raise SystemExit('frame: '+pat)
    sub(r'<title>.*?</title>', f"<title>{e(c['name'])} · {slug.upper()} explained</title>")
    sub(r'<meta name="description" content="[^"]*">', f'<meta name="description" content="{e(c["lede"])}">')
    sub(r'data-problem="[^"]*"', f'data-problem="{c["problem"]}"')
    pid = c['problem']
    sub(r'<div class="crumbs">.*?</nav>', f'<div class="crumbs"><span class="mono">{pid.upper()}</span><b>{e(c["problem_title"])}</b></div>\n<nav class="paper-links" aria-label="About this problem"><a href="/problems/{pid}.html">Problem page</a><a href="/problems/{pid}.html#cite">Citation</a></nav>')
    sub(r'<p class="kicker">.*?</p>', f'<p class="kicker">{e(c["kicker"])}</p>')
    sub(r'<h1>.*?</h1>', f'<h1>{e(c["name"])}</h1>')
    sub(r'<p class="lede">.*?</p>', f'<p class="lede">{e(c["lede"])}</p>')
    sub(r'href="[^"]*">Read the paper ↗', f'href="{c["url"]}">Read the paper ↗')
    sub(r'<p class="copynote">.*?</p>', f'<p class="copynote">{c["copynote"]}</p>')
    top = f'<h1 class="title">{e(c["paper"])}</h1><p class="author">{e(c["authors"])}</p><p class="date">An independent exposition by the OPAC and Stanley Problems library</p>'
    ref = f'<section class="osec"><h2 class="unnumbered">Reference</h2><p>[1] {c["reference"]}</p></section>'
    a, b = t.index('<div id="transcript">'), t.index('</article>', t.index('<div id="transcript">'))
    t = t[:a]+'<div id="transcript">'+top+''.join(body)+ref+'</div>\n '+t[b:]
    sub(r'<footer class="foot">.*?</footer>', f'<footer class="foot"><a href="../problems/{pid}.html#research">Back to {pid.upper()}</a> · <a target="_blank" rel="noopener" href="{c["url"]}">Original paper ↗</a></footer>')
    sub(r'<script id="paper-data" type="application/json">.*?</script>', '<script id="paper-data" type="application/json">'+json.dumps(data, ensure_ascii=False).replace('</', '<\\/')+'</script>')
    page.write_text(t, encoding='utf-8')
    sentence_notes.build(slug)


if __name__ == '__main__':
    for s in sys.argv[1:]: build(s)
