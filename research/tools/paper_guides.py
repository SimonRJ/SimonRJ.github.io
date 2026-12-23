"""Build source-ordered reading copies for the shared interactive paper reader."""
from hashlib import sha256
from html import escape
from pathlib import Path
import json
import re

ROOT = Path(__file__).resolve().parents[2]
INDEX = ROOT/'problems/guides'


def asset(name):
    digest = sha256((ROOT/'assets'/name).read_bytes()).hexdigest()[:12]
    return '../assets/' + name + '?v=' + digest


def link(url, name):
    return '<a target="_blank" rel="noopener" href="' + escape(url) + '">' + escape(name) + '</a>'


def text(value):
    """Leave TeX in text nodes until the shared reader calls KaTeX."""
    return escape(value, quote=False)


def typeset(body):
    # A table is a block with ;; between rows, and | between cells outside maths.
    if ';;' not in body:
        return text(body)
    start = body.rindex('{{', 0, body.index(';;'))
    end = body.index('}}', body.rindex(';;')) + 2
    while end < len(body) and body[end] == '}':
        end += 1
    rendered = [text(body[:start]), '<div class="data-wrap" tabindex="0"><table>']
    for i, row in enumerate(body[start+2:end-2].split(';;')):
        cells = ['']
        for part in re.split(r'(\$[^$]*\$)', row):
            pieces = [part] if part.startswith('$') else part.split('|')
            cells[-1] += pieces[0]
            cells.extend(pieces[1:])
        if not i:
            width = len(cells)
        if len(cells) != width:
            raise ValueError('Uneven columns in ' + row)
        tag = 'td' if i else 'th'
        rendered.append('<tr>' + ''.join(f'<{tag}>{text(value)}</{tag}>' for value in cells) + '</tr>')
    return ''.join(rendered) + '</table></div>' + text(body[end:])


def guide_page(record, data, slots):
    pid, url = record['id'], record['page']
    slug = pid.lower()
    paper, lean = slots['paper'], slots['lean']
    if data['href'] != paper['href'] or data['title'] != paper['title']:
        raise ValueError(pid + ' source differs from reading copy')
    pages, pdf, edition = data['pages'], data['pdf'], data['edition']
    title = text(data.get('editionTitle', data['title']))
    byline = text(data['by'].split(' · ')[0]) if pid != 'Other-05' else text(data['by'])
    roadmap = [['front','Front page', 'Title and authors']]
    notes, sections, figures, first = {}, [], {}, {}
    symbols = {}
    for term, desc, ident in data['gloss']:
        symbols.setdefault(ident, []).append([term, text(desc)])

    def add(key, page, kind, head, say, why='', viz=''):
        if key in notes or not head or not say:
            raise ValueError(pid+' invalid step '+key)
        note = dict(kind=kind, head=text(head), say=text(say), page=page)
        if why:
            note['why'] = text(why)
        if key in symbols:
            note['sym'] = symbols[key]
        if viz:
            note['viz'] = viz
        notes[key] = note

    add('front', 1, 'Front page', 'How to read this paper', data['intro'],
        'Follow the numbered argument with Next part. Choose a page or an illustration to go straight to a calculation.')
    add('title', 1, 'Title', data.get('editionTitle',data['title']), data['scope'])
    add('authors', 1, 'Authors', 'Who wrote the paper?', data['by'] + '. The reading copy follows ' + edition + '.')
    sections.append(f'''<header class="r front" data-r="front">
    <div class="edition">{text(edition)} · {pages} pages</div>
    <h2 class="r ptitle" data-r="title">{title}</h2>
    <p class="r pauthor" data-r="authors">{byline}</p></header>''')
    current_page = 0
    for i, section in enumerate(data['sections'], 1):
        sec = 'r' + str(i)
        heading = section['title']
        page = section['page']
        first.setdefault(page, sec)
        end = section['parts'][-1]['page']
        loc = 'p. '+str(page) if page == end else f'pp. {page}–{end}'
        roadmap.append([sec, heading, loc])
        add(sec, page, 'Section', heading, section['summary'])
        sections.append(f'<section class="r sec" data-r="{sec}"><h3>{text(heading)}</h3>')
        for j, part in enumerate(section['parts'], 1):
            ident = f'{sec}-{j}'
            pg, kind = part['page'], part['kind']
            viz = part.get('viz','')
            add(ident,pg,kind,part['head'],part['say'],part.get('why',''),viz)
            first.setdefault(pg, ident)
            if not current_page <= pg <= pages:
                raise ValueError(pid+' page out of order at '+ident)
            if pg != current_page:
                current_page = pg
                sections.append(f'<div class="folio">{link(pdf+"#page="+str(pg),"PDF p. "+str(pg)+" ↗")}</div>')
            marker = ''
            if viz:
                new = viz not in figures
                figures.setdefault(viz, ident)
                if new and viz!='example':
                    marker = (f'<figure class="plate" data-plate="{escape(viz)}">'
                              '<figcaption><span class="try">Animate</span> '+text(part['head'])+'</figcaption></figure>')
                else:
                    marker = '<span class="try">' + ('Try it' if viz=='example' else 'Animate') + '</span> '
            lab = ''
            if re.search(r'\d',kind) or kind.lower() in ('proposition','theorem','conjecture','lemma','claim','definition','proof','corollary','remark'):
                lab = '<strong class="locator">'+text(kind)+'</strong> '
            sections.append(f'<div class="r passage" data-r="{ident}">{marker}{lab}{typeset(part["text"])}</div>')
        sections.append('</section>')
    if list(first)!=list(range(1,pages+1)) or len(figures)<5 or 'example' not in figures:
        raise ValueError(pid+' incomplete pages or figures')
    if not set(symbols).issubset(notes):
        raise ValueError(pid+' unresolved glossary')
    slots['explained']['badge'] = f'{len(notes)} parts'
    glossary = [[term,text(desc),anchor] for term,desc,anchor in data['gloss']]
    intro = (
        '<h2 class="p-head">Read alongside the paper</h2><div class="p-say">'
        '<p>Choose a passage for a plain-language explanation. Tap it again to see the section around it.</p>'
        '<p>Use <b>Next part</b> or the arrow keys to follow the argument in order. '
        'Select a picture to inspect it frame by frame or press <b>Play</b>.</p></div>'
        '<div class="p-why"><h3>Lean coverage</h3><p>'+text(lean['meta'])+'</p></div>'
        '<div>'+link(lean['href'],'Open Lean project ↗')+'</div>')
    config = dict(id=slug, roadmap=roadmap, glossary=glossary, x=notes, intro=intro,
                  pages=first, pdf=pdf, figures=figures, redirect=data.get('redirect',{}))
    payload = json.dumps(config, ensure_ascii=False, separators=(',',':')).replace('<',r'\u003c')
    related = [link(data['href'],'Publication ↗')] if data['href']!=pdf else []
    related.extend(link(href,name+' ↗') for name,href in data.get('related',[]))
    related = '<div class="versions">' + ' · '.join(related) + '</div>' if related else ''
    total = len(notes)
    return f'''<!doctype html>
<!-- Generated by research/tools/paper_guides.py from problems/guides/{slug}.json -->
<html lang="en-AU">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>{title} · {pid} explained · Combinatorics Library</title>
<meta name="description" content="{escape(data['intro'])}">
<link rel="canonical" href="https://simonrj.github.io/read/{slug}.html">
<link rel="icon" href="../assets/mark.svg" type="image/svg+xml">
<link rel="stylesheet" href="../assets/katex/katex.min.css">
<link rel="stylesheet" href="{asset('reader.css')}">
<link rel="stylesheet" href="{asset('papers/guides.css')}">
<script src="../assets/katex/katex.min.js" defer></script>
<script src="../assets/katex/contrib/auto-render.min.js" defer></script>
<script src="{asset('papers/'+slug+'-demo.js')}" defer></script>
<script src="{asset('papers/'+slug+'-viz.js')}" defer></script>
<script src="{asset('papers/guides.js')}" defer></script>
<script src="{asset('reader.js')}" defer></script>
</head>
<body>
<a class="skip" href="#paper">Skip to the paper</a>
<header class="top">
 <a class="brand" href="/"><img src="../assets/mark.svg" width="28" height="28" alt="">Combinatorics Library</a>
 <a class="back" href="{url}#research">← {pid} · Research</a>
</header>
<section class="intro">
 <p class="kicker">Explained paper &nbsp; / &nbsp; {text(paper['badge'])}</p>
 <h1>{title}</h1>
 <p class="byline">{text(data['by'])}</p>
 <p class="lede">{text(data['intro'])}</p>
 <div class="tools">
  <button type="button" class="btn primary" id="start">Walk me through it</button>
  <button type="button" class="btn" data-go="{figures['example']}">Try the example</button>
  <button type="button" class="btn" id="resume" hidden>Resume</button>
  <button type="button" class="btn" id="glossBtn" aria-expanded="false" aria-controls="gloss">Symbols</button>
  <button type="button" class="btn" id="labels" aria-pressed="false">Show the parts</button>
  <button type="button" class="btn" id="compare" aria-pressed="false" hidden>Read with PDF</button>
  <a class="btn ghost" href="{escape(pdf)}" target="_blank" rel="noopener">Original PDF ↗</a>
 </div>
 {related}
 <div class="indexes">
  <label>Contents<select id="contents" aria-label="Jump to section"></select></label>
  <label>Paper page<select id="pages" aria-label="Jump to page"></select></label>
  <label>Illustrations<select id="figures" aria-label="Jump to illustration"></select></label>
 </div>
 <nav class="roadmap" aria-label="Sections in the paper" id="roadmap"></nav>
 <div class="progress" aria-live="polite"><span class="bar"><i id="pbar"></i></span><span id="ptext">0 of {total} parts explored</span></div>
</section>
<aside class="gloss" id="gloss" hidden aria-label="Symbols used in the paper"><div class="gloss-in" id="glossList"></div></aside>
<div class="reader">
 <div id="original" hidden>
  <div class="original-bar">
    <button type="button" class="btn" id="close-pdf">← Reading copy</button>
    <span id="source-page"></span>
    <a href="{escape(pdf)}" id="direct" target="_blank" rel="noopener">Open PDF ↗</a>
  </div>
  <div id="source-frame"></div>
 </div>
 <article class="sheet" id="paper" tabindex="-1">
  <p class="copynote">Reading copy in our own words, following {text(edition)}. The page links open the authors’ original. The illustrations and worked examples are drawn for this reader.</p>
  {chr(10).join(sections)}
 </article>
 <aside class="panel" id="panel" aria-label="Explanation" aria-live="polite"><div class="panel-in" id="panelIn"></div></aside>
</div>
<footer class="foot">
 <p>{link(data['href'],data['title'])} · {text(data['by'])}</p>
 <p>{link(lean['href'],'External Lean project')} · {text(lean['meta'])}</p>
 <p><a href="{url}#research">Return to {pid}</a> · <a href="/problems/?resource=explained">All explained papers</a></p>
</footer>
<script id="paper-data" type="application/json">{payload}</script>
</body></html>
'''


def build(problems):
    for record in problems:
        slots = {s['kind']:s for s in record['slots']}
        if not slots.get('explained',{}).get('guide'):
            continue
        slug = record['id'].lower()
        if list(slots) != ['lean','paper','explained'] or slots['explained']['href'] != 'read/'+slug+'.html':
            raise ValueError('Invalid research links for '+slug)
        data = json.loads((INDEX / (slug+'.json')).read_text(encoding='utf-8'))
        target = ROOT / slots['explained']['href']
        target.parent.mkdir(exist_ok=True)
        target.write_text(guide_page(record, data, slots), encoding='utf-8')
