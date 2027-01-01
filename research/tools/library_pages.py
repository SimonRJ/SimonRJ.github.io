"""Write accessible catalogue pages and a sitemap from the same data as the interactive UI."""
from html import escape as esc
from pathlib import Path
from urllib.parse import urljoin
from hashlib import sha256
import json, discovery, paper_pages, titles
from share_cards import cards

ROOT = Path(__file__).resolve().parents[2]
BASE = 'https://simonrj.github.io'
NAME = 'Combinatorics Library'
LEAN = {'full':'Complete', 'conditional':'Conditional', 'progress':'In progress', 'external':'External', 'none':'No project listed'}
# Question videos (mp4) that still say "open" although the problem has been solved since; the live film is right.
OLD_VIDEOS = {('Other-03','problem'), ('Other-04','problem')}


def ref(name):
    digest = sha256((ROOT/'assets'/name).read_bytes()).hexdigest()[:12]
    return '/assets/'+name+'?v='+digest


def link(path, text):
    return '<a href="{}">{}</a>'.format(esc(urljoin('/', path)), titles.html(text))


def render_record(p):
    h = p['history']
    lean = next((s['href'] for s in p['slots'] if s['kind']=='lean' and s['href']), '')
    out = [link('/problems/', 'All problems'), f'<h1>{esc(p["id"])} · {titles.html(p["title"])}</h1>',
           f'<p>{esc(p["label"])} · Lean 4 — {link(lean,p["leanLabel"]) if lean else esc(p["leanLabel"])} · {esc(p["publication"]["label"])}</p>',
           f'<p>{esc(h.get("origin_label") or "Posed by")} · {esc(h["posed_by"])} ({h["posed_year"]})</p>']
    if h['solved_by']:
        label = {'Proposed':'Proof proposed by', 'Announced':'Announced by'}.get(p['label'],'Result by')
        out.append(f'<p>{label} {esc(h["solved_by"])} ({h["solved_year"]})</p>')
    if not h['checked']:
        out.append('<p>Historical attribution or date awaits confirmation.</p>')
    if p.get('relatedFilm'):
        alt=p['relatedFilm']
        out.append('<p>Same question, another film · '+link(alt['href']+'#video',alt['id']+' · '+alt['text'])+'</p>')
    out += [f'<p>{esc(p["explain"])}</p>', f'<p>Catalogue review · {p["reviewed"]}</p>']
    result = {'Proposed':'Proposed answer', 'Announced':'Announced answer'}.get(p['label'],'Result')
    for title, section in [('Question',p['statement']),(result,p['statement'].get('solution'))]:
        if section:
            f = section['formal']
            out.append('<h2'+(' id="question"' if title=='Question' else '')+'>'+title+'</h2>')
            for text in [*f.get('definitions', []), f['statement'], f.get('note',''), *f.get('known', []), f.get('caveat','')]:
                if text:
                    out.append('<p>'+esc(text)+'</p>')
            if not f['checked']:
                out.append('<p>Statement awaits confirmation against the original source.</p>')
            if f.get('sourceURL'):
                out.append('<p>'+link(f['sourceURL'],f['source'])+'</p>')
    part = p['statement'].get('partial')
    if part:
        out.append('<h2>Partial solution</h2>')
        for title, items in (('Solved so far',part['solved']),('Still open',part['open'])):
            out.append('<h3>'+title+'</h3><ul>'+''.join('<li>'+esc(s)+(' ('+esc(who)+')' if who else '')+'</li>' for s,who in items)+'</ul>')
    cmp = p['statement'].get('comparison')
    if cmp:
        names = [x['name'] for x in cmp['papers']]
        out.append('<h2 id="compare">'+esc(cmp['title'])+'</h2><p>'+esc(cmp['intro'])+'</p>')
        for x in cmp['papers']:
            out.append('<h3>'+esc(x['name'])+'</h3><p>'+esc(x['meta'])+'</p><ol>'+''.join('<li>'+esc(s)+'</li>' for s in x['steps'])+'</ol><p>'+link(x['read'],'Read it explained')+' · '+link(x['source'],'Original paper')+'</p>')
        out.append('<h3>What they share</h3><ul>'+''.join('<li>'+esc(s)+'</li>' for s in cmp['same'])+'</ul><h3>What is different</h3>')
        out += [f'<p>{esc(a)}. {esc(names[0])}: {esc(b)}. {esc(names[1])}: {esc(c)}.</p>' for a,b,c in cmp['rows']]
        out.append('<h3>Released on the same day</h3><p>'+esc(cmp['timing']['text'])+'</p><ul>'+''.join('<li>'+esc(a)+' · '+esc(b)+'</li>' for a,b in cmp['timing']['events'])+'</ul><p>'+esc(cmp['timing']['note'])+'</p>')
    out += ['<h2>References and resources</h2>']
    for ref in [p['cite']['original'],*p['cite']['solutions']]:
        out.append('<p>'+link(ref['url'],ref['text'])+('' if ref['checked'] else ' (unconfirmed)')+'</p>')
    for s in p['slots']:
        # Lean proofs and explained papers have pages of their own, /lean/ and /read/, and no tile here.
        if s['kind']=='paper' and s['href']:
            out.append('<p>'+link(s['href'],s['title'])+' · '+esc(s['meta'])+'</p>')
            for ref in s.get('also', []):
                out.append('<p>'+link(ref['href'],ref['title'])+'</p>')
    if p['leanSupplement'] and not lean:
        scope=p['publication'].get('leanScope','External files outside the library’s build checks.')
        out.append('<p>'+link(p['leanSupplement'],'Supplementary Lean files')+' · '+esc(scope)+'</p>')
    out.append('<h2 id="video">Films</h2>')
    for kind, video in p['videos'].items():
        name={'partial':'Partial solution'}.get(kind,kind.title())+' video'
        if (p['id'],kind) in OLD_VIDEOS: name+=' · older file, made before the solution; the film on this page is newer'
        out.append('<p>'+(link(video['src'],name) if video.get('src') else name+' · it is drawn live on this page')+'</p>')
        if video.get('captions'):
            out.append('<details><summary>Read the captions</summary>'+''.join(
                '<p>0:%02d · %s</p>' % (int(t),esc(line)) for t,line in video['captions'])+'</details>')
    return '\n'.join(out)


# All the films are on the overview page, which loads each one when it is chosen. Set this to True to put every
# film on its own problem's page as well.
FILMS_ON_PROBLEM_PAGES = False


def films_for(view, stem):
    """The film scripts that a page loads, in order."""
    if view=='home':return ['katex/katex.min.css','long/kit.css','films/kit.js','katex/katex.min.js','long/kit.js','films/stage.js','films/list.js','play.js']
    own='films/'+stem+'.js'
    return ['films/kit.js',own] if FILMS_ON_PROBLEM_PAGES and view=='detail' and (ROOT/'assets'/own).exists() else []


def build(problems):
    assets = ['workspace.css','welcome.css','library-nav.css','library.css','discovery.css','discovery.js','library-nav.js','lean/catalog.js',
              'problems.js','welcome.js','workspace.js']
    # The Lean page has the same frame and list. Its own scripts come before workspace.js, which asks them what to show.
    lean = ['workspace.css','library-nav.css','library.css','discovery.css','list.css','lean/viewer.css','lean/evidence.css','lean/page.css',
            'library-nav.js','lean/catalog.js','problems.js','lean/summaries.js','lean/guide.js','lean/viewer.js','lean/evidence.js','lean/page.js','workspace.js']
    # A problem without an explained paper has a note at /read/#<id>. The papers themselves get their frame from paper_pages.py.
    # list.css holds the place, the width and the look of the problem list, for every page that shows it.
    papers = ['workspace.css','library-nav.css','library.css','discovery.css','list.css','papers/page.css',
              'library-nav.js','problems.js','papers/page.js','workspace.js']
    header = f'''<header id="library-header"><div class="library-inner"><a class="wordmark" href="/"><img src="/assets/logo.svg" alt="{NAME}" width="217" height="40"></a><a href="/problems/">Problems</a><a href="/lean/">Lean projects</a><a href="/read/">Explained Papers</a><a href="/simons-six/">Simon’s Six</a></div></header>'''
    nav = '''<nav class="nav" id="nav" hidden aria-label="Problem index">
<div class="nav-inner"><label class="search"><span class="sr">Search index</span><input id="q" type="search" placeholder="Search the index" autocomplete="off"><kbd>/</kbd></label>
<div id="tree"></div></div>
</nav>'''
    styles = '\n'.join(f'<link rel="stylesheet" href="{ref(n)}">' for n in assets if n.endswith('.css'))
    scripts = '\n'.join(f'<script src="{ref(n)}" defer></script>' for n in assets if n.endswith('.js'))
    paths = ['/', '/lean/', '/rights/', '/privacy/']
    def write(path, view, title, desc, body, schema=None, tags='', card='library'):
        title=titles.text(title)
        if view=='detail':
            card=Path(path).stem
            if card=='opac-038':
                title='OPAC-038 disproved · Negative entries in symmetric group character tables · Simon Watts'
            else:title=title.removesuffix(' · '+NAME)+' · '+by_page[path]['topic']
            quick,more=extras[path]
            body=body.replace('</h1>','</h1>'+quick,1)+more
        image=BASE+'/assets/share/'+card+'.png'
        if view=='publications':
            body='<div class="publication">'+body+'<div class="paper-actions"><a href="/read/">Explained Papers</a><a href="/updates/">Updates</a><a href="/feed.xml">RSS</a></div></div>'
        else:body+='<a href="/read/">Explained Papers</a> · <a href="/updates/">Updates</a> · <a href="/simon-watts/">Simon Watts</a>'
        
        url = BASE+path
        meta = json.dumps({'@context':'https://schema.org','@type':'WebPage' if view=='detail' else 'CollectionPage',
            'name':title,'url':url,'description':desc,'isPartOf':{'@type':'WebSite','name':NAME,'url':BASE+'/'}},
            ensure_ascii=False).replace('<',r'\u003c')
        if schema:
            meta=json.dumps({'@context':'https://schema.org',**schema},ensure_ascii=False).replace('<',r'\u003c')
        moving=films_for(view, Path(path).stem)
        css=styles+''.join('\n<link rel="stylesheet" href="'+ref(n)+'">' for n in [n for n in moving if n.endswith('.css')]+['play.css'] if moving)
        if view=='detail':css+='\n<link rel="stylesheet" href="'+ref('list.css')+'">'
        js=scripts if view!='publications' else '\n'.join(f'<script src="{ref(n)}" defer></script>' for n in ['library-nav.js','discovery.js'])
        own={'lean':lean,'papers':papers}.get(view)
        if own:
            css='\n'.join(f'<link rel="stylesheet" href="{ref(n)}">' for n in own if n.endswith('.css'))
            js='\n'.join(f'<script src="{ref(n)}" defer></script>' for n in own if n.endswith('.js'))
        section='papers' if path.startswith('/publications/') else view  # the tab that the top bar marks
        if moving:  # they come first, because welcome.js and workspace.js place them
            js=''.join(f'<script src="{ref(n)}" defer></script>\n' for n in moving if n.endswith('.js'))+js
        target = ROOT / path.lstrip('/')
        if path.endswith('/'):
            target /= 'index.html'
        math = '' if view not in ('detail','lean','papers') else '''<link rel="stylesheet" href="/assets/katex/katex.min.css">
<script src="/assets/katex/katex.min.js" defer></script>
<script src="/assets/katex/contrib/auto-render.min.js" defer></script>'''
        last = ''
        if view=='papers':
            # A note opens from the list, as the papers do (paper_pages.py): the last page stays until the new one is drawn.
            last = '\n'+'\n'.join(l for l in (math+'\n'+js).split('\n') if l.startswith('<script')).replace(' defer>','>')+'\n<i id="list-drawn" hidden></i>'
            math, js = '\n'.join(l for l in math.split('\n') if not l.startswith('<script')), '<link rel="expect" href="#list-drawn" blocking="render">'
        target.write_text(f'''<!doctype html>
<!-- Generated with research/tools/build_site.py -->
<html lang="en-AU"><head>
<meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1">
<title>{esc(title)}</title>
<meta name="description" content="{esc(desc)}">
<link rel="canonical" href="{url}">
<meta property="og:type" content="website"><meta property="og:site_name" content="{NAME}">
<meta property="og:title" content="{esc(title)}"><meta property="og:url" content="{url}">
<meta property="og:description" content="{esc(desc)}">
<script type="application/ld+json">{meta}</script>
{tags}<link rel="alternate" type="application/rss+xml" title="Research updates" href="/feed.xml">
<meta property="og:image" content="{image}"><meta property="og:image:width" content="1200"><meta property="og:image:height" content="630">
<meta property="og:image:alt" content="{esc(title)}"><meta name="twitter:card" content="summary_large_image">
<meta name="theme-color" content="#fcfcf8"><link rel="icon" href="/assets/icon.svg" type="image/svg+xml">
<link rel="preload" href="/assets/fonts/inter-latin.woff2" as="font" type="font/woff2" crossorigin>
<link rel="preload" href="/assets/fonts/serif.ttf" as="font" type="font/ttf" crossorigin>
{math}
{css}
{js}
</head>
<body data-view="{section}">
<a class="skip" href="#main">Skip to content</a>
{header}
<div class="shell">
{nav}
<main id="main" tabindex="-1"><article class="static-record">
{body}
</article></main>
</div>{last}
</body></html>
''',encoding='utf-8')
    by_page={p['page']:p for p in problems}
    for folder in ['publications','updates','simon-watts']:
        (ROOT/folder).mkdir(exist_ok=True)
    extras,records=discovery.build(ROOT,BASE,problems,write,paths)
    cards(ROOT,problems)
    paths.append(discovery.PDF)
    desc = 'Explore open problems, solutions and Lean 4 formalisations in combinatorics, with original sources, short films and interactive papers.'
    listing = ''.join('<li>'+link(p['page'],p['id']+' · '+p['title'])+' — '+esc(p['label'])+
                      (' (also '+esc(p['crossListOf'])+')' if p.get('crossListOf') else '')+'</li>\n' for p in problems)
    total = sum(not p.get('crossListOf') for p in problems)
    write('/','home','OPAC, Stanley and other problems · '+NAME,desc,
          '<h1>Combinatorics Library</h1><p>'+desc+'</p><p>'+link('/problems/',f'Browse all {total} problems')+'</p><h2>Simon’s Six, OPAC, Stanley and other problems</h2><ul>'+listing+'</ul>')
    # This address only leads on: to the first problem beside the list, or to the first one that the link asks for
    # (workspace.js, openList). Readers without JavaScript see the plain list. It is not in the sitemap.
    go = ('<script>if(!location.search&&location.hash.length<2)location.replace("'+problems[0]['page']+'#list");'
          'else{document.documentElement.style.visibility="hidden";'
          'setTimeout(function(){document.documentElement.style.visibility=""},4000)}</script>\n')
    write('/problems/','problems','All problems · '+NAME,
          'Simon’s Six, OPAC, Stanley and other combinatorics problems, with the status of each one.',
          '<h1>All problems</h1><ul>'+listing+'</ul>',tags=go)
    paper_pages.build(problems,records,ref,header,nav)
    # /read/ opens the first explained paper beside the list. With #<id> it shows the note for a problem without one.
    go = ('<script>if(location.hash.length<2)location.replace("'+paper_pages.first(problems)+'");'
          'else{document.documentElement.style.visibility="hidden";'
          'setTimeout(function(){document.documentElement.style.visibility=""},4000)}</script>\n')
    explained = [p for p in problems if paper_pages.reader(p)]
    write('/read/','papers','Explained Papers · '+NAME,
          'Read the papers behind the problems. Every passage and formula opens a plain explanation, with pictures and activities.',
          f'<h1>Explained Papers</h1><p>{len(explained)} of the {total} problems have a paper to read here with a plain explanation of every step.</p><ul>'+
          ''.join('<li>'+esc(p['id'])+' · '+titles.html(p['title'])+' — '+' · '.join(link(href,title) for href,title in paper_pages.papers(p))+'</li>\n' for p in explained)+'</ul>',tags=go)
    (ROOT/'lean').mkdir(exist_ok=True)
    proofs = [p for p in problems if p['leanStatus']!='none']
    write('/lean/','lean','Lean projects · '+NAME,
          'What has been proved in Lean 4 for each problem, in words and in maths, with the assumptions, the files and the proof itself.',
          f'<h1>Lean projects</h1><p>{len(proofs)} of the {total} problems have a Lean proof or a Lean project to read. The page needs JavaScript to show them. The source is in <a href="https://github.com/SimonRJ/simonrj.github.io/tree/main/research">the research folders</a> and in the projects linked from each problem.</p><ul>'+
          ''.join(f'<li><a href="/lean/#{p["id"].lower()}">{esc(p["id"])} · {titles.html(p["title"])}</a> — {esc(p["leanLabel"])}</li>\n' for p in proofs)+'</ul>')
    for p in problems:
        paths.append(p['page'])
        write(p['page'],'detail',p['id']+' · '+p['title']+' · '+NAME,
              p['label']+' · '+p['topic']+'. '+p['explain'][:210].rsplit(' ',1)[0]+'…' if len(p['explain'])>210 else p['label']+' · '+p['topic']+'. '+p['explain'],
              render_record(p))
        for s in p['slots']:
            if s['kind']=='explained' and s['href']:
                paths.append(urljoin('/',s['href']))
                paths.extend(urljoin('/',a['href']) for a in s.get('also',[]) if a['href'].startswith('read/'))
    paths.append('/opac-038/lecture.html')
    paths.extend('/'+file.parent.relative_to(ROOT).as_posix()+'/' for file in sorted((ROOT/'simons-six').rglob('index.html'))
                 if file.parent.name != 'two-colours')
    (ROOT/'sitemap.xml').write_text('<?xml version="1.0" encoding="UTF-8"?>\n<urlset xmlns="http://www.sitemaps.org/schemas/sitemap/0.9">\n'+
        ''.join('  <url><loc>'+esc(BASE+path)+'</loc></url>\n' for path in dict.fromkeys(paths))+'</urlset>\n')
    (ROOT/'robots.txt').write_text('User-agent: *\nAllow: /\nSitemap: '+BASE+'/sitemap.xml\n')
