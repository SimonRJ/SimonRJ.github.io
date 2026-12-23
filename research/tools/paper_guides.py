"""Build interactive original-paper pages for the shared interactive paper reader."""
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
    source = json.loads((ROOT/'problems/coordinates'/(slug+'.json')).read_text(encoding='utf-8'))
    roadmap = [['front','Front page', 'Title and authors']]
    notes, sheets, figures, first = {}, [], {}, {}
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

    # The paper comes directly from the original PDF. Editorial text is restricted
    # to the sidebar. The order of stepping is the order of the printed passages.
    for i, section in enumerate(data['sections'], 1):
        sec = 'r'+str(i)
        pg, end = section['page'], section['parts'][-1]['page']
        heading = section['title']
        roadmap.append([sec, heading, f'p. {pg}' if pg==end else f'pp. {pg}–{end}'])
        add(sec, pg, 'Section', heading, section['summary'])
        for j, part in enumerate(section['parts'], 1):
            ident = f'{sec}-{j}'
            viz = part.get('viz','')
            add(ident, part['page'], part['kind'], part['head'], part['say'], part.get('why',''), viz)
            notes[ident]['parent'] = sec
            notes[ident]['detail'] = typeset(part['text'])
            if viz:
                figures.setdefault(viz, ident)
    notes['title']['parent'] = notes['authors']['parent'] = 'front'
    ordered = {'front': notes['front']}
    for page,layout in enumerate(source['pages'],1):
        width,height=layout['w'],layout['h']
        first[page]=layout['regions'][0][0]
        spans=[]
        for ident, boxes in layout['regions']:
            if ident in ordered or notes[ident]['page']!=page or not boxes:
                raise ValueError(f'{pid} invalid page {page} target {ident}')
            ordered[ident]=notes[ident]
            y=min(b[1] for b in boxes)
            end=max(b[3] for b in boxes)
            label=escape(notes[ident]['kind']+' · '+notes[ident]['head'])
            spans.append(f'<span class="r zone" role="button" data-r="{ident}" aria-label="{label}" '
                         f'style="top:{100*y/height:.4f}%;height:{100*(end-y)/height:.4f}%"></span>')
        sheets.append(f'<section class="leaf" aria-label="Page {page}" data-page="{page}">'
                      f'<div class="pdf-margin"><span>Page {page} of {pages}</span>{link(pdf+"#page="+str(page),"Open page ↗")}</div>'
                      f'<div class="paper-scroll"><div class="paper-page" style="aspect-ratio:{width}/{height};--pad:{layout["pad"]}">'
                      '<div class="source-media"></div><div class="page-wait">Loading the original page…</div>'
                      +''.join(spans)+'</div></div></section>')
    if set(notes)!=set(ordered) or set(symbols)-set(ordered) or list(first)!=list(range(1,pages+1)):
        raise ValueError(pid+' incomplete source coverage')
    slots['explained']['badge'] = f'{len(notes)} parts'
    glossary = [[term,text(desc),anchor] for term,desc,anchor in data['gloss']]
    intro = (
        '<h2 class="p-head">Explore the original paper</h2>'
        '<div class="p-say"><p>Hover over the paper to preview an explanation. Click or tap a sentence, formula or figure to keep it here.</p>'
        '<p>Select the same passage again to see the surrounding section. Use the arrows or <b>Next part</b> to follow the argument.</p></div>'
        '<div class="p-why"><h3>What the paper shows</h3><p>'+text(data['intro'])+'</p></div>'
        '<div class="p-say"><b>Lean coverage</b><p>'+text(lean['meta'])+'</p></div>'
        '<div>'+link(lean['href'],'Open Lean project ↗')+'</div>')
    config = dict(id=slug, roadmap=roadmap, glossary=glossary, x=ordered, intro=intro,
                  pages=first, pdf=pdf, figures=figures, redirect=data.get('redirect',{}),
                  original=source, sourceURL=pdf, native=(pid=='Other-18'))
    if edition.startswith('arXiv ') and pdf.startswith('https://arxiv.org/pdf/') and not pdf.endswith(edition[6:]):
        config['editionURL']='https://arxiv.org/pdf/'+edition[6:]
    credit=''
    if pid=='Other-05':
        config['sourceURL']='../assets/papers/originals/2612.02085v2.pdf'
        credit=' · Unmodified PDF · '+link('https://creativecommons.org/licenses/by/4.0/','CC BY 4.0')
    payload = json.dumps(config,ensure_ascii=False,separators=(',',':')).replace('<',r'\u003c')
    related = ' · '.join(link(href,name+' ↗') for name,href in data.get('related',[]))
    related = '<p>'+related+'</p>' if related else ''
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
<script src="{asset('papers/original.js')}" defer></script>
<script src="{asset('reader.js')}" defer></script>
</head>
<body class="facsimile">
<a class="skip" href="#paper">Skip to the paper</a>
<header class="top">
 <a class="brand" href="/"><img src="../assets/mark.svg" width="28" height="28" alt="">Combinatorics Library</a>
 <a class="back" href="{url}#research">← {pid} · Research</a>
</header>
<section class="intro">
 <p class="kicker">Explained paper &nbsp; / &nbsp; {text(paper['badge'])}</p>
 <h1>{title}</h1>
 <p class="byline">{text(data['by'])}</p>
 <p class="lede">Hover or tap the paper to explore a passage. Select it again to see the section around it.</p>
 <div class="tools">
  <button type="button" class="btn primary" id="start">Walk me through it</button>
  <button type="button" class="btn" data-go="{figures['example']}">Try the example</button>
  <button type="button" class="btn" id="resume" hidden>Resume</button>
  <button type="button" class="btn" id="glossBtn" aria-expanded="false" aria-controls="gloss">Symbols</button>
  <button type="button" class="btn" id="labels" aria-pressed="false">Show the parts</button>
  <a class="btn ghost" href="{escape(pdf)}" target="_blank" rel="noopener">Original PDF ↗</a>
 </div>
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
 <div class="document-stack">
  <nav class="paper-tools" aria-label="Paper controls">
   <button id="pageBack" type="button" aria-label="Previous page">‹</button>
   <label>Page <input id="pageNumber" type="number" min="1" max="{pages}" value="1" aria-label="Source page"> / {pages}</label>
   <button id="pageNext" type="button" aria-label="Next page">›</button>
   <span class="grow"></span>
   <button type="button" id="minus" aria-label="Zoom out of paper">−</button>
   <button type="button" id="fit" title="Toggle fit to page or text">Fit page</button>
   <button type="button" id="plus" aria-label="Zoom in on paper">+</button>
  </nav>
  <div class="load-error" hidden id="pdf-error"></div>
  <article class="sheet" id="paper" tabindex="-1">
   <div class="r source-credit" role="button" data-r="front">{text(edition)}{credit}</div>
   {chr(10).join(sheets)}
  </article>
  <div class="local-copy">
   <a target="_blank" rel="noopener" href="{escape(pdf)}">Original PDF ↗</a>
   <label>Open a copy on this device<input id="local-pdf" type="file" accept=".pdf,application/pdf"></label>
   <span id="file-status" role="status"></span>
  </div>
 </div>
 <aside class="panel" id="panel" aria-label="Explanation" aria-live="polite"><div class="panel-in" id="panelIn"></div></aside>
</div>
<footer class="foot">
 {related}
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
