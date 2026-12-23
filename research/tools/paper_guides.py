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
        'Follow the numbered argument with Next part. Choose an illustration to go straight to a calculation.')
    add('title', 1, 'Title', data.get('editionTitle',data['title']), data['scope'])
    add('authors', 1, 'Authors', 'Who wrote the paper?', data['by'] + '. The reading copy follows ' + edition + '.')

    # Editorial text is restricted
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
    source = 'https://arxiv.org/html/'+edition.split()[1] if edition.startswith('arXiv ') else ''
    transcript = '' if source else (ROOT/'assets/papers'/f'{slug}-text.html').read_text()
    config = dict(id=slug, roadmap=roadmap, glossary=[[k,text(d),a] for k,d,a in data['gloss']],
                  x=notes, figures=figures, redirect=data.get('redirect',{}),source=source)
    payload=json.dumps(config,ensure_ascii=False,separators=(',',':')).replace('<',r'\u003c')
    template=(ROOT/'read/opac-038.html').read_text()
    top=template[:template.index('<script src="../assets/papers/')]
    top=re.sub(r'<title>.*?<meta name="theme-color"',f'<title>{title} · {pid}</title>\n<meta name="theme-color"',top,flags=re.S)
    top+=f'<link rel="stylesheet" href="{asset("papers/native.css")}">\n'
    for script in ['purify.min',slug+'-demo',slug+'-viz','native']:
        top+=f'<script src="{asset("papers/"+script+".js")}" defer></script>\n'
    top+=template[template.index('</head>'):template.index('<h1>')].replace('../#opac-038','../problems/'+slug+'.html').replace('OPAC-038 · Solution paper, explained',pid+' · Research paper, explained')
    credit = link(source or data['href'],edition)
    if slug=='other-05':
        credit+=' · '+link('https://creativecommons.org/licenses/by/4.0/','CC BY 4.0')
    top+=f"""<h1>{title}</h1>
 <p class="lede">{text(data['intro'])}</p>
 <div class="tools">
  <button disabled class="btn primary" id="start">Walk me through it</button>
  <button disabled class="btn" id="labels" aria-pressed="false">Show the parts</button>
  <button disabled class="btn" id="glossBtn" aria-expanded="false" aria-controls="gloss">Symbols</button>
  <select disabled aria-label="Jump to illustration" class="btn" id="figures"><option value="">Illustrations</option></select>
  {link(data['href'],'Research source ↗')}
 </div>
"""
    top+=template[template.index(' <nav class="roadmap"'):template.index('  <p class="copynote"')]
    return top+f"""  <p class="copynote">{text(data['by'])} · {credit}. {'HTML supplied by arXiv.' if source else 'Converted from the authors’ TeX.'} Explanations and animations by the library.</p>
  <p id="loading" role="status">Preparing the paper…</p>
  <div id="transcript">{transcript}</div>
 </article>
 <aside class="panel" id="panel" aria-label="Explanation" aria-live="polite"><div class="panel-in" id="panelIn"></div></aside>
</div>
<footer class="foot"><a href="../problems/{slug}.html#research">Back to {pid}</a> · {link(data['pdf'],'Original paper ↗')}</footer>
<script id="paper-data" type="application/json">{payload}</script>
</body></html>
"""


def build(problems):
    for record in problems:
        slots={s['kind']:s for s in record['slots']}
        if not slots.get('explained',{}).get('guide'):continue
        slug=record['id'].lower()
        # Published readers have per-edition attribution and independent guides.
        # Never restore full text or automatic loading during a catalogue rebuild.
        if (ROOT/'read'/(slug+'.html')).is_file(): continue
        raise ValueError('Review source rights and create a guide before listing '+slug)
