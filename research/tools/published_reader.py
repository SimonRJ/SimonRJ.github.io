"""Build a reader that shows a published paper unchanged, with this library's notes beside it.

python3 research/tools/published_reader.py [slug]

assets/papers/<slug>-text.html holds the paper exactly as published. Never edit it. The notes are in
research/tools/annotations/<slug>.txt. This script only adds tags round the paper's own words, so that a tap
can find the right note, and stops if a single character of the text has changed. Pictures and notes stay
outside the paper: in the panel beside it and in a separate section below it.
"""
from html import escape, unescape
from pathlib import Path
import json, re, subprocess, sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT/'research/tools'))
from original_readers import MATH, asset

OPEN = 'target="_blank" rel="noopener"'
UNCHANGED = 'The words, formulas, {parts} and their order are the authors’. Only the format differs: it is set as a web page, so lines and pages break in other places and the journal’s {left} are left out.'
EDITIONS = {}
EDITIONS['other-14'] = dict(pid='Other-14',
    journal='https://www.combinatorics.org/ojs/index.php/eljc/article/view/v31i3p35',
    title='Improved Lower Bound for Frankl’s Union-Closed Sets Conjecture',
    lede='Take a collection of sets in which joining any two gives another set of the collection. Must some element lie in at least half of the sets? Nobody knows, but this paper proves 38 percent. Here is the whole paper, word for word. Tap any passage or formula and a plain explanation opens beside it, often with a picture you can move.',
    road=[['front', 'Start here', 'The question'], ['S1', 'Introduction', 'All the results'], ['S2', 'From many to two', 'Lemmas 5 and 6'], ['S3', 'One of them is zero', 'Lemma 7'],
        ['S4', 'Conclusion', 'Back to sets'], ['SA', 'The golden inequality', 'Appendix'], ['SA1', 'Near 0.618', 'Table 1'], ['SA2', 'The middle', 'Table 2'], ['SA3', 'Close to 1', 'By hand']],
    symbols=[[r'\mathcal F', 'The family of sets. The union of any two of them is in it again.', 'T2'],
           [r'\varphi', r'The golden number $(\sqrt5-1)/2\approx0.618$, with $\varphi^2=1-\varphi$.', 'b19'],
           [r'\phi', 'The average of a rule. Not the same letter as the golden number.', 'b8'],
           [r'\phi^*', 'The smallest average that passes the test.', 'def'],
           [r'\mu', 'A rule for picking a random number between 0 and 1.', 'b8'],
           [r'\mathcal M_\phi', r'All rules with average $\phi$.', 'b8'],
           ['H(x)', 'The surprise of a coin that shows heads with chance $x$.', 'b10'],
           [r'F(\mu)', 'The surprise after joining minus the surprise before.', 'eq1'],
           [r'\mathbb E', '“The average of”.', 'eq1'],
           [r'\gamma', 'The running total: the chance that the pick is at most $x$.', 'b29b'],
           [r'\delta_x', 'The rule that always picks $x$.', 'b55'],
           ['G(x)', r'The gap $\varphi H(x^2)-xH(x)$.', 'Gdef'],
           ['L(x)', 'The bend of $G$ without its denominator.', 'b119'],
           [r'\varepsilon', 'A very small positive number.', 'b48']],
    about='The published paper by Ryan Alweiss, Brice Huang and Mark Sellke, word for word, under CC BY-ND 4.0.', lang='en-US',
    credit='Ryan Alweiss, Brice Huang and Mark Sellke, <em>The Electronic Journal of Combinatorics</em> 31(3) (2024), #P3.35, <a '+OPEN+' href="https://doi.org/10.37236/12232">doi.org/10.37236/12232</a>. © The authors. Shared under the <a '+OPEN+' href="https://creativecommons.org/licenses/by-nd/4.0/">CC BY-ND 4.0</a> licence. '+UNCHANGED.format(parts='figure, tables', left='page footers'))
EDITIONS['other-17'] = dict(pid='Other-17',
    journal='https://doi.org/10.1002/jgt.70029',
    title='R(5, 5) ≤ 46',
    lede='Every graph on 46 vertices contains five mutually adjacent vertices or five mutually non-adjacent ones. This is the published proof, word for word. Tap any passage or formula and an explanation opens beside it, often with a picture you can move.',
    road=[['front', 'Start here', 'The question'], ['S1', 'Introduction', 'Bounds and the excess identity'], ['S2', 'The method in outline', 'Gluing along an edge'], ['S3', 'Dense graphs', 'Four catalogues'], ['S4', 'The linear estimate', 'Who can balance the excess?'],
          ['S5', 'Which gluings are enough', 'Proposition 5.3 and Theorem 5.4'], ['S6', 'First computation', 'Up to 37 vertices'], ['S7', 'Second computation', 'In three phases'], ['S8', 'Conclusions', 'The limit of the method'], ['app', 'A census', 'Appendix A']],
    symbols=[['R(s,t)', 'The least order that forces an $s$-clique or an independent $t$-set.', 'p3'],
             [r'\mathcal R(s,t,n)', 'The graphs on $n$ vertices without an $s$-clique and without an independent $t$-set, up to isomorphism.', 'p6'],
             ['E(s,t,n)', 'The largest number of edges of such a graph. The smallest is $e(s,t,n)$.', 'p6'],
             ['F', 'A hypothetical graph in $\\mathcal R(5,5,46)$. The proof shows that it does not exist.', 'p21'],
             ['F_v^+', 'The graph induced on the neighbours of $v$.', 'p9'],
             ['F_v^-', 'The graph induced on the non-neighbours of $v$.', 'p9'],
             [r'\text{excess}(F)', 'A sum over all vertices that is always 0.', 'eq1'],
             [r'G\cup_KH', 'Two overlapping neighbourhoods, with the pairs between $A$ and $B$ undecided.', 'p14'],
             ['L_1', 'The extra vertices added to a gluing problem.', 'p17'],
             ['E_1, E_2, E_3', 'Classes of dense neighbourhoods. They lower the excess estimate by at most 5, 2 and 1.', 'p68'],
             ['D_3', 'The 31 graphs with 21 vertices and 107 edges.', 'p53'],
             ['P_k(G)', 'The pointed graphs from $G$ without the $k-1$ hardest ones.', 'p69'],
             ['F[E]', 'The graph induced on the exceptional vertices.', 'p70'],
             [r'\alpha', 'The total loss from neighbourhoods, $5m_1+2m_2+m_3$.', 'p78'],
             [r'\beta', 'The total loss from dual neighbourhoods.', 'p78'],
             ['n_{21}', 'The number of exceptional vertices of degree 21.', 'p79']],
    about='The published paper by Vigleik Angeltveit and Brendan D. McKay, word for word, under a CC BY-NC-ND licence.', lang='en-AU',
    credit='Vigleik Angeltveit and Brendan D. McKay, <em>Journal of Graph Theory</em> 112 (2026), 198–208, <a '+OPEN+' href="https://doi.org/10.1002/jgt.70029">doi.org/10.1002/jgt.70029</a>. © 2026 The Author(s), published by Wiley Periodicals LLC. Shared for non-commercial use under the <a '+OPEN+' href="https://creativecommons.org/licenses/by-nc-nd/4.0/">Creative Commons Attribution-NonCommercial-NoDerivs</a> licence. '+UNCHANGED.format(parts='figures, table', left='page headers and footers'))


def words(html):
    """The text alone, so that two versions of the paper can be compared."""
    s = unescape(re.sub(r'<[^>]+>', '', html))
    return re.sub(r'\s+', '', s.replace(r'\leqslant', r'\le').replace(r'\geqslant', r'\ge'))


def build(SLUG):
    e = EDITIONS[SLUG]; PID, JOURNAL, TITLE, LEDE, ROAD, SYMBOLS = (e[k] for k in ('pid', 'journal', 'title', 'lede', 'road', 'symbols'))
    text = (ROOT/f'assets/papers/{SLUG}-text.html').read_text(encoding='utf-8')
    lines = text.split('\n')
    # Blocks are numbered in reading order. One that has an id in the paper keeps it as its name.
    block, count = {}, 0
    for i, line in enumerate(lines):
        m = re.match(r'<(h1|h2|h3|p|div class="eq"|figure|section|li|ol)([^>]*)>', line)
        if not m: continue
        count += 1
        own = re.search(r'id="([\w-]+)"', m[2])
        name = own[1] if own else {'h1': 'title', 'section': 'abstract', 'ol': 'list'}.get(m[1]) or ('authors' if 'names' in m[2] else 'dates' if 'dates' in m[2] else f'b{count}')
        block[name] = block[f'b{count}'] = i
    notes, figures, tex, opens, closes, used = {}, {}, [s[0] for s in SYMBOLS], {}, {}, []

    def note(key, kind, row):
        head, say, why, viz = ([c.strip() for c in row]+['']*4)[:4]
        if key in notes or not head or not say: raise SystemExit('bad note '+key)
        notes[key] = dict(kind=kind, head=head, say=say, **({'why': why} if why else {}), **({'viz': viz} if viz else {}))
        for part in (head, say, why): tex.extend(m[1] for m in MATH.finditer(part))
        # Keep a full stop on the same line as a short formula.
        for part in ('head', 'say', 'why'):
            if part in notes[key]: notes[key][part] = re.sub(r'((?<![\w$\\])\$(?:[^$\\]|\\.){1,30}\$[,.;:!?)]+)', r'<span class="nb">\1</span>', notes[key][part])
        if viz: figures.setdefault(viz, key)

    here, kind, cuts = None, '', {}
    for row in (ROOT/f'research/tools/annotations/{SLUG}.txt').read_text(encoding='utf-8').splitlines():
        if not row.strip() or row.startswith('#'): continue
        cells = re.split(r'\s\|(?=\s|$)', row)
        if row.startswith('~ '):
            i, start = block[here], cells[0][2:].strip()
            if lines[i].count(start) != 1: raise SystemExit(f'{here}: {start!r} found {lines[i].count(start)} times')
            key = f'{here}.{len(cuts.setdefault(here, []))+1}'
            cuts[here].append((lines[i].index(start), key)); note(key, kind, cells[1:]); continue
        place, kind = cells[0].strip(), cells[1].strip()
        if ' = ' in place:
            here, span = place.split(' = '); a, b = (block[x] for x in span.split('..'))
            while lines[b].startswith('<li') or lines[a:b+1] and '<ol' in ''.join(lines[a:b+1]) and '</ol>' not in ''.join(lines[a:b+1]): b += 1
            opens.setdefault(a, []).append((b, here)); closes.setdefault(b, []).append((a, here)); used += range(a, b+1) if b-a < 3 else []
        else:
            here = place
            if here != 'front':
                if here not in block: raise SystemExit('no block '+here)
                used.append(block[here])
        note(here, kind, cells[2:])
    missing = [n for n, i in block.items() if i not in used and re.fullmatch(r'b\d+', n) and not lines[i].startswith('<ol')]
    covered = {i for a in opens for b, _ in opens[a] if b-a >= 3 for i in (a,)}
    missing = [n for n in missing if block[n] not in covered]
    if missing: raise SystemExit('no note for '+' '.join(missing))

    for here, places in cuts.items():
        i = block[here]; line = lines[i]; end = line.rindex('</p>')
        for at, key in sorted(places, reverse=True):
            part = line[at:end]
            if len(re.findall(r'<(?!/|br|wbr|img)', part)) != len(re.findall('</', part)): raise SystemExit(key+': cut through a tag')
            line = line[:at]+f'<span class="r" data-r="{key}">'+part.rstrip()+'</span>'+part[len(part.rstrip()):]+line[end:]
            end = at
        lines[i] = line
    wrapped = {here for a in opens for _, here in opens[a]}
    for name, i in block.items():
        if name in notes and name not in wrapped:
            tag = lines[i][:lines[i].index('>')]
            tag = re.sub('class="', 'class="r ', tag, count=1) if 'class="' in tag else tag+' class="r"'
            lines[i] = tag+f' data-r="{name}"'+lines[i][lines[i].index('>'):]
    # Longer groups open first and close last. Groups that start on the same line are nested.
    for a, group in opens.items():
        tags = ''
        for b, here in sorted(group, reverse=True):
            k = notes[here]['kind']; cls = {'Section': 'sec', 'Appendix': 'sec', 'References': 'refs', 'Proof': 'proof'}.get(k if b-a > 2 or k != 'Proof' else '', 'group')
            t = 'section' if cls == 'sec' or cls == 'refs' and k == 'References' else 'div'
            tags += f'<{t} class="{cls} r" data-r="{here}">'
            closes[b] = [(x, (h, t) if h == here else h) for x, h in closes[b]]
        lines[a] = tags+lines[a]
    for b, group in closes.items():
        lines[b] += ''.join(f'</{h[1]}>' for _, h in sorted(group, key=lambda g: -g[0]))
    paper = '\n'.join(lines)
    paper = re.sub(r'\\\((.+?)\\\)', r'<span class="math inline">\\(\1\\)</span>', paper, flags=re.S)
    paper = re.sub(r'\\\[(.+?)\\\]', r'<span class="math display">\\[\1\\]</span>', paper, flags=re.S)
    paper = re.sub(r'\\([lg])e(?![a-zA-Z])', r'\\\1eqslant', paper)
    if words(paper) != words(text): raise SystemExit('the paper has changed')

    viz = (ROOT/f'assets/papers/{SLUG}-viz.js').read_text(encoding='utf-8')
    for name in figures:
        if not re.search(r"\(\s*'"+name+"'", viz): raise SystemExit('no picture called '+name)
    for name in re.findall(r"^(?:widget|scene|steps)\('(\w+)'", viz, re.M):
        if name not in figures: raise SystemExit('no passage shows the picture '+name)
    for s in SYMBOLS:
        if s[2] not in notes: raise SystemExit('symbol without a place '+s[0])
        tex.extend(m[1] for m in MATH.finditer(s[1]))
    data = dict(id=SLUG, written=True, regions=True, pictures=True, source='', redirect={}, roadmap=ROAD, glossary=SYMBOLS, x=notes, figures=figures, skip=[])
    payload = json.dumps(data, ensure_ascii=False, separators=(',', ':')).replace('<', r'\u003c')
    css = ''.join(f'<link rel="stylesheet" href="{asset(c)}">\n' for c in ('katex/katex.min.css', 'reader.css', 'formula.css', 'visual-guide.css', 'papers/native.css', 'papers/labs.css', 'papers/published.css'))
    js = ''.join(f'<script src="{asset(s)}" defer></script>\n' for s in ('papers/labs.js', 'papers/labs-plan.js', 'formula.js', 'papers/written.js', f'papers/{SLUG}-viz.js', 'papers/published.js', 'visual-guide.js', 'katex/katex.min.js', 'katex/contrib/auto-render.min.js', 'papers/purify.min.js', 'papers/native.js'))
    out = 'target="_blank" rel="noopener"'
    page = f'''<!doctype html>
<html lang="en-AU"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1">
<title>{TITLE} · {PID} paper, explained</title>
<meta name="description" content="{e["about"]} Every passage and formula opens a plain explanation, and many open a picture you can move.">
<meta name="theme-color" content="#ffffff">
<link rel="canonical" href="https://simonrj.github.io/read/{SLUG}.html">
<link rel="icon" href="../assets/mark.svg" type="image/svg+xml">
<link rel="preload" href="../assets/fonts/bricolage-latin.woff2" as="font" type="font/woff2" crossorigin>
<link rel="preload" href="../assets/fonts/inter-latin.woff2" as="font" type="font/woff2" crossorigin>
{css}{js}</head>
<body class="long published">
<a class="skip" href="#paper">Skip to the paper</a>
<header class="top">
 <a class="brand" href="../problems/{SLUG}.html"><img src="../assets/mark.svg" alt="" width="22" height="22"><span>OPAC and Stanley Problems</span></a>
 <span class="crumb">{PID} · Research paper, explained</span>
</header>

<section class="intro">
 <p class="kicker">Read the real paper</p>
 <h1>{TITLE}</h1>
 <p class="lede">{LEDE}</p>
 <div class="credit">
  <p><strong>The paper, unchanged.</strong> {e["credit"]}</p>
  <p><strong>Our additions, kept apart.</strong> The explanations beside the paper and the pictures and activities are by this library. They are not part of the paper, and the authors and the journal have not reviewed or endorsed them.</p>
 </div>
 <div class="tools">
  <button disabled class="btn primary" id="start">Walk me through it</button>
  <button disabled class="btn" id="labels" aria-pressed="false">Show the parts</button>
  <button disabled class="btn" id="glossBtn" aria-expanded="false" aria-controls="gloss">Symbols</button>
  <select disabled aria-label="Jump to illustration" class="btn" id="figures"><option value="">Illustrations</option></select>
  <a {out} href="{JOURNAL}">Original at the journal ↗</a>
 </div>
 <nav class="roadmap" aria-label="How the paper is built" id="roadmap"></nav>
 <div class="progress" aria-live="polite"><span class="bar"><i id="pbar"></i></span><span id="ptext">0 of 0 parts explored</span></div>
</section>

<aside class="gloss" id="gloss" hidden aria-label="Symbols used in this paper"><div class="gloss-in" id="glossList"></div></aside>

<div class="reader">
 <div class="column">
  <p id="loading" role="status">Preparing the paper…</p>
  <article class="sheet" id="paper" tabindex="-1" lang="{e["lang"]}"><div id="transcript">
{paper.strip()}
</div></article>
 </div>
 <aside class="panel" id="panel" aria-label="Explanation by this library" aria-live="polite"><p class="ours">Our explanation. Not part of the paper.</p><div class="panel-in" id="panelIn"></div></aside>
</div>
<section class="extras" id="extras" aria-label="Pictures and activities by this library" hidden></section>
<footer class="foot"><span><a href="../problems/{SLUG}.html#research">Back to {PID}</a> · <a href="../rights/#{SLUG}-paper">Rights and credits</a> · <a {out} href="{JOURNAL}">Original paper ↗</a></span></footer>
<script id="paper-data" type="application/json">{payload}</script>
</body></html>
'''
    (ROOT/f'read/{SLUG}.html').write_text(page, encoding='utf-8')
    # The address that showed the paper alone for a short time leads here.
    (ROOT/f'read/{SLUG}-paper.html').write_text(f'''<!doctype html>
<html lang="en-AU"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1">
<title>{TITLE}</title>
<link rel="canonical" href="https://simonrj.github.io/read/{SLUG}.html">
<meta http-equiv="refresh" content="0; url={SLUG}.html">
<script>location.replace('{SLUG}.html'+location.hash)</script>
</head><body><p>The paper and its explanations are now on one page: <a href="{SLUG}.html">{TITLE}</a>.</p></body></html>
''', encoding='utf-8')
    done = subprocess.run(['node', str(ROOT/'research/tools/check_originals.js')], input=json.dumps({SLUG: sorted(set(tex))}), text=True)
    print(f'{SLUG}: {len(notes)} notes, {len(figures)} pictures, {paper.count("math inline")+paper.count("math display")} formulas in the paper')
    if done.returncode: sys.exit(done.returncode)


if __name__ == '__main__':
    for slug in sys.argv[1:] or EDITIONS: build(slug)
