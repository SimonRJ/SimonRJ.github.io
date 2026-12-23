"""Generate Simon’s Six from six_text.py and the same JS used by the online examples."""
import hashlib,json,subprocess,zipfile
from html import escape as e
from pathlib import Path
from six_text import records

root=Path(__file__).resolve().parents[2]
site=root/'simons-six'
base='https://simonrj.github.io'
home='/simons-six/'
review=home+'literature/'
archive=home+'Simons-Six-Experiments.zip'
def path(r):return home+r['slug']+'/'
def ref(s):
    return '/'+s+'?v='+hashlib.sha256((root/s).read_bytes()).hexdigest()[:12]
def link(url,text):
    return f'<a href="{e(url)}">{e(text)}</a>'
def references(r):
    return '<ul>'+''.join('<li>'+link(u if u.startswith('http') else 'https://arxiv.org/abs/'+u,t)+'<span>'+e(d)+'</span></li>' for t,u,d in r['refs'])+'</ul>'
def statement(r):
    return r['before']+'\n\\[\n'+r['formula']+'\n\\]\n'.rstrip()
def save(url,title,summary,main,lab=False):
    script=''
    if lab:script=f'''<link rel="stylesheet" href="/assets/katex/katex.min.css">
<script defer src="/assets/katex/katex.min.js"></script><script defer src="/assets/katex/contrib/auto-render.min.js"></script>
<script defer src="{ref('simons-six/lab.js')}"></script>'''
    meta=json.dumps({'@context':'https://schema.org','@type':'WebPage' if lab else 'CollectionPage','name':title,'url':base+url,'description':summary,'isPartOf':{'@type':'WebSite','name':'Combinatorics Library','url':base+'/'},'dateModified':'2026-12-21'},ensure_ascii=False)
    out=root/url[1:]/'index.html'
    out.parent.mkdir(parents=True,exist_ok=True)
    out.write_text(f'''<!doctype html>
<html lang="en-AU"><head>
<meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1">
<title>{e(title)} · Combinatorics Library</title>
<link rel="canonical" href="{base+url}"><meta name="description" content="{e(summary)}">
<meta property="og:title" content="{e(title)}"><meta property="og:type" content="website"><meta property="og:description" content="{e(summary)}">
<meta property="og:url" content="{base+url}"><meta property="og:image" content="{base}/assets/share/library.png">
<meta name="twitter:card" content="summary_large_image"><meta name="theme-color" content="#fcfcf8">
<script type="application/ld+json">{meta}</script>
<link rel="icon" href="/assets/mark.svg"><link rel="alternate" type="application/rss+xml" href="/feed.xml" title="Research updates">
<link rel="stylesheet" href="{ref('assets/library-nav.css')}"><link rel="stylesheet" href="{ref('simons-six/six.css')}">
<script defer src="{ref('assets/library-nav.js')}"></script>{script}
</head><body data-view="six"><a class="skip" href="#main">Skip to content</a>
<header id="library-header"><div class="library-inner"><a class="wordmark" href="/">Combinatorics Library</a><a href="{home}">Simon’s Six</a></div></header>
<main id="main" tabindex="-1">{main}</main>
<footer>{link(home,'Simon’s Six')}{link(review,'Literature review')}{link('/simon-watts/','Simon Watts')}{link('/problems/','Problem catalogue')}</footer>
</body></html>''')
def tab(rows):
    return '<table>'+''.join('<tr>'+''.join(f'<th scope="col">{v}</th>' if not i else f'<td>{v}</td>' for v in row)+'</tr>' for i,row in enumerate(rows))+'</table>'
def build():
    samples=json.loads(subprocess.check_output(['node','-e','console.log(JSON.stringify(require("./lab.js").map(f=>f(0).draw(0))))'],cwd=site))
    deck=''
    reviewbody=''
    for i,r in enumerate(records):
        sid=f'SS-{i+1:02d}'
        title=r['title']
        art,answer,caption=samples[i]
        deck+=f'''<a class="card" href="{path(r)}"><div class="art" aria-hidden="true">{art}</div>
<div class="inside"><div class="id">{sid} · {r['topic']}</div><h2>{title}</h2><p>{r['question']}</p><b>Explore the problem →</b></div></a>'''
        reviewbody+=f'''<section id="{r['slug']}"><div class="id">{sid} · {r['topic']}</div><h2>{link(path(r),title)}</h2><p>{r['scope']}</p>
<p><strong>Search terms included</strong> {r['terms']}.</p>{references(r)}</section>'''
        opt=''.join('<option>'+e(v)+'</option>' for v in r['variants'])
        nextone=records[(i+1)%6]
        logs=' · '.join(link(home+'experiments/results/'+f+'.txt','Data' if len(r['files'])==1 else ('Enumeration' if not j else 'Simulation')) for j,f in enumerate(r['files']))
        body=f'''<nav class="crumbs" aria-label="Section">{link(home,'← Simon’s Six')}<span>Problem {i+1} of 6</span></nav>
<div class="feature"><article><div class="id">{sid} · {r['topic']}</div><h1>{title}</h1>
<p class="lead">{r['question']}</p><p>{r['intro']}</p><p>{r['tryit']}</p>
<div class="links"><a class="primary" href="#statement">Read the conjecture ↓</a>{link('#evidence','Evidence')}{link('#references','Prior work')}</div></article>
<figure id="lab" data-index="{i}" aria-labelledby="example"><figcaption><span id="example" class="kicker">{r['label']}</span><span id="counter"></span></figcaption>
<div id="scene">{art}</div><div id="feedback" aria-live="polite" aria-atomic="true"><strong id="result">{answer}</strong><span id="caption">{caption}</span></div>
<div id="controls" hidden><select id="variant" aria-label="Choose example">{opt}</select>
<div class="row"><button id="prev" aria-label="Previous example">←</button><input type="range" min="0" max="1" value="0" id="position" aria-label="Example number"><button id="next" aria-label="Next example">→</button><button id="play">Play</button></div></div>
<noscript>Enable JavaScript to step through the examples.</noscript></figure></div>
<div class="content"><div>
<section id="statement"><div class="id">Proposed conjecture · {sid}</div><h2>Formal statement</h2><p>{e(r['before'])}</p>
<div class="tex" tabindex="0" role="region" aria-label="Conjecture formula">\\[{e(r['formula'])}\\]</div><p>{e(r['after'])}</p></section>
<details><summary>Statement in LaTeX</summary><pre id="source">{e(statement(r))}</pre></details>
<button hidden id="copy">Copy LaTeX</button>
<section id="evidence"><h2>{r['evidence']}</h2><p>{r['introdata']}</p>{tab(r['table'])}
<p class="links">{logs}{link(archive,'Code and research notes ↓')}</p></section>
<section><h2>Where to start</h2><p>{r['attack']}</p><p>Have a proof, a counterexample or an earlier reference? Include {sid} and enough detail to check your argument in a {link('https://github.com/SimonRJ/SimonRJ.github.io/issues','GitHub issue')}.</p></section></div>
<aside><div id="references"><div class="id">Literature · 21 December 2026</div><h3>What is already known?</h3><p>{r['scope']}</p>{references(r)}
{link(review+'#'+r['slug'],'Review the search and its limits →')}</div>
<div><h3>Research status</h3><p>Part of Simon Watts’s AI-assisted collection. No matching proof or counterexample was found in this review. Priority is unconfirmed. The experiments have no formal verification.</p>{link(*r['related'])}</div></aside></div>
<nav class="crumbs" aria-label="Next problem">{link(home,'All six')}{link(path(nextone),nextone['title']+' →')}</nav>'''
        save(path(r),title+' · Simon’s Six',r['question']+' Explore an animated example, the mathematical statement and its antecedents.',body,True)
    save(home,'Simon’s Six · Six conjectures in combinatorics','Six proposed combinatorics conjectures with animated examples, formal statements, reproducible experiments and a review of prior work.',f'''
<section class="intro"><div><div class="id">Six conjectures in combinatorics</div><h1>Simon’s <em>Six</em></h1>
<p class="by">{link('/simon-watts/','Simon Watts')} · 21 December 2026 · AI-assisted research</p></div>
<div><p>Can the pieces of a tree tell you how it grew? Do signs in a character table behave like coin flips? Try a small example, then take on the general question.</p>
<div class="links">{link(review,'Literature review →')}{link(archive,'Download experiments ↓')}</div></div></section>
<div class="grid">{deck}</div>
<section class="note"><h2>About the six</h2><p>These are proposed conjectures. Several extend earlier questions. Each page identifies the closest work found and separates finite checks from predictions. The review found no exact match for the six full statements, but cannot establish priority or rule out a proof elsewhere.</p><p>{link(review,'Read the source notes and search limits →')}</p></section>''')
    save(review,'Literature review · Simon’s Six','Earlier results, search terms and remaining questions for six candidate conjectures in combinatorics.',f'''
<article class="review"><nav class="crumbs">{link(home,'← Simon’s Six')}<span>21 December 2026</span></nav>
<h1>Literature review</h1><p class="lead">What each conjecture adds to earlier work</p>
<p>This AI-assisted review searched the open web and arXiv titles, abstracts and full text, including equivalent formulations and possible counterexamples. It checked papers, preprints, conference and research pages, OPAC, MathOverflow and relevant sequence data. The links below identify the closest precedents found. Their authors have not been asked to endorse these proposals.</p>
<p><strong>Finding.</strong> No exact earlier statement, proof or disproof was located for any of the six full formulations. There are direct precedents for special cases. The review does not establish originality. It cannot rule out different terminology, unindexed work, private correspondence or a solution implicit in a more general result. Recent preprints are reported as claims by their authors.</p>
<nav class="links" aria-label="Jump to review">{''.join(link('#'+r['slug'],f'SS-{i+1:02d}') for i,r in enumerate(records))}</nav>
{reviewbody}<p>{link('https://github.com/SimonRJ/SimonRJ.github.io/issues','Suggest a missing reference or correction')}</p></article>''')
    with zipfile.ZipFile(site/'Simons-Six-Experiments.zip','w',zipfile.ZIP_DEFLATED) as z:
        for f in sorted((site/'experiments').rglob('*')):
            if f.is_file():
                item=zipfile.ZipInfo('Simons-Six/'+f.relative_to(site/'experiments').as_posix(),(2026,12,21,0,0,0))
                z.writestr(item,f.read_bytes(),compress_type=zipfile.ZIP_DEFLATED)
        z.writestr(zipfile.ZipInfo('Simons-Six/statements.tex',(2026,12,21,0,0,0)),r'\documentclass{article}\usepackage{amsmath,amssymb}\begin{document}\section*{Simon’s Six}Simon Watts, 21 December 2026. AI-assisted proposals. See the accompanying notes for earlier work and qualifications.'+'\n'+'\n'.join(r'\section*{'+r['title']+'}\n'+statement(r) for r in records)+r'\end{document}')
if __name__=='__main__':build()
