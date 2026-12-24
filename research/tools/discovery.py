"""Publication records, topic links and RSS from the curated register."""
import json,re,paper_pages
from html import escape as e
from urllib.parse import urljoin
from datetime import datetime,timezone
from email.utils import format_datetime
from collections import defaultdict

PDF="/publications/opac-038.pdf"
ABSTRACT="""For every sufficiently large n, an irreducible character of Sₙ is negative on at least 55.9% of its conjugacy classes. This disproves Hopkins's OPAC-038. We construct rows of length asymptotic to (4/5)n¹ᐟ⁴ for which the fraction of zeros tends to zero and the fraction of negatives tends to 1−exp(−16π/(25√6)) = 0.55993458…. The same limit holds after zero entries are removed. Lean 4 verifies these statements, the comparison with sign for Miller's statistic and a strict parity imbalance. A separate argument for a family of rows depending on 0 < γ < 1 would raise the lower bound for the lower limits of both maxima to 1−1/e. That improvement depends on the full comparison in Proposition 2."""
def anchor(url,text):
    return f'<a href="{e(urljoin("/",url))}">{e(text)}</a>'

def fields(bib):
    return {k:v.replace(r'\"a','ä').replace(r"\'e",'é').replace(r"\'o",'ó').translate(str.maketrans('','','{}$')).replace('--','–')
            for k,v in re.findall(r'^\s*(\w+)\s*=\s*\{(.*)\},?\s*$',bib,re.M)}

def build(root,base,problems,write,paths):
    source=root/"research/opac/opac-038/project/paper/main.pdf"
    if source.exists():(root/PDF[1:]).write_bytes(source.read_bytes())
    records={}
    links=defaultdict(list)
    extras={}
    pages=defaultdict(list)
    for p in problems:
        for i,c in enumerate(p['cite']['solutions']):
            if not c.get('checked'):continue
            key=p['id'].lower()+('-'+str(i+1) if i else '')
            records.setdefault(c['url'],(key,c,[]))[2].append(p)
    rows=[]
    profile=[]
    def page(path,title,description,body,schema=None,tags='',card='library'):
        paths.append(path)
        write(path,'publications',title,description,body,schema,tags,card)
    for src,(key,c,group) in records.items():
        p=group[0]
        bib=c['bibtex']
        f=fields(bib)
        title=f['title']
        path='/publications/'+key+'.html'
        if 'Watts, Simon' in bib and 'doi.org/' in src:
            bib=bib.replace(src,base+path)
        download='/publications/'+key+'.bib'
        (root/download[1:]).write_text(bib.strip()+'\n')
        names=[' '.join(reversed(n.split(', ',1))) for n in f.get('author','').split(' and ') if n]
        watts='Simon Watts' in names
        is038=key=='opac-038'
        pdf=PDF if is038 else c.get('pdf','')
        if src.startswith('https://arxiv.org/abs/'):pdf=src.replace('/abs/','/pdf/')
        elif src.endswith('.pdf'):pdf=src.replace('github.com/','raw.githubusercontent.com/').replace('/blob/','/')
        elif f.get('eprint') and f.get('archivePrefix','').lower()=='arxiv':pdf='https://arxiv.org/pdf/'+f['eprint']
        year=f.get('year','')
        date='2026-12-15' if is038 else year
        ids=' · '.join(a['id'] for a in group)
        row=f'<li><small>{ids} &nbsp; / &nbsp; {year}</small>{anchor(path,title)}<span>{e(", ".join(names))}</span></li>'
        rows.append(row)
        if watts:profile.append(row)
        actions=[anchor(src,'DOI record' if 'doi.org' in src else 'Original source')]
        if pdf:actions.insert(0,anchor(pdf,'Paper PDF'))
        for a in group:
            pages[a['id']].append(path)
            links[a['id']].append(anchor(path,'Publication'+(' '+str(sum('>Publication' in x for x in links[a['id']])+1) if len(a['cite']['solutions'])>1 else '')))
            if pdf:links[a['id']].append(anchor(pdf,'PDF' if len(a['cite']['solutions'])==1 else 'PDF '+str(len(links[a['id']])//2+1)))
            for s in a['slots']:
                if s['kind'] in ['lean','explained'] and s.get('href'):
                    actions.append(anchor(s['href'],a['id']+((' · Explanatory guide' if s.get('meta','').startswith('Explanatory guide') else ' · Interactive paper') if s['kind']=='explained' else ' · Lean project')))
        if is038:actions.extend([anchor('https://hexagonmath.org/2612.06810v1','Hexagon preprint'),anchor('/opac-038/lecture.html','Narrated lecture'),anchor('/research/opac/opac-038/project/explainer/slides.pdf','Slides')])
        authors=', '.join(anchor('/simon-watts/',n) if n=='Simon Watts' else e(n) for n in names)
        body=f'<small>{ids} &nbsp; / &nbsp; {e(p["publication"]["label"])}</small><h1>{e(title)}</h1><p>{authors} · {date}</p>'
        if is038:body+='<h2>Abstract</h2><p>'+e(ABSTRACT)+'</p>'
        body+='<div class="paper-actions">'+''.join(dict.fromkeys(actions))+'</div>'
        if is038:body+='<p>Sam Hopkins asked whether the sign row eventually has the most negative entries. Theorem A gives a counterexample. The maximum possible proportion remains open.</p>'
        body+='<h2>Problem context</h2>'+''.join('<p>'+anchor(a['page'],a['id']+' · '+a['title'])+'<br>'+e(a['explain'])+'</p>' for a in group)
        body+=f'<h2>Cite this work</h2><p>{e(c["text"])}</p><div class="paper-actions"><a download href="{download}">Download BibTeX</a><button hidden id="copy-bib">Copy BibTeX</button></div><pre id="bib">{e(bib)}</pre>'
        article=bool(names) and key!='opac-036'
        schema={'@type':'ScholarlyArticle' if article else 'CreativeWork','name':title,'headline':title,'url':base+path,'sameAs':src,'datePublished':date,'author':[{'@type':'Organization' if n in ['OpenAI',"David Anderson's project"] else 'Person','name':n} for n in names]}
        if is038:schema.update(abstract=ABSTRACT,version='1.0.0',inLanguage='en')
        if f.get('doi'):schema['identifier']='https://doi.org/'+f['doi']
        if pdf:schema['encoding']={'@type':'MediaObject','encodingFormat':'application/pdf','contentUrl':urljoin(base,pdf)}
        meta=[('title',title),('publication_date',date.replace('-','/')),('doi',f.get('doi')),('journal_title',f.get('journal')),('volume',f.get('volume')),('issue',f.get('number'))]+[('author',n) for n in names]
        if pdf.startswith('/'):meta.append(('pdf_url',base+pdf))
        tags=''.join(f'<meta name="citation_{k}" content="{e(v)}">\n' for k,v in meta if v and article)
        page(path,title+' · '+(', '.join(names) or ids),c['text'],body,schema,tags,p['id'].lower())
    # This address was the Publications tab. It leads on to the Explained Papers, which link each record. The plain
    # list is for readers without JavaScript, so the address is not in the sitemap.
    go='<script>location.replace("'+paper_pages.first(problems)+'")</script>\n'
    write('/publications/','publications','Papers and sources · Combinatorics Library','The papers and other sources cited for results, by problem.','<small>Research library</small><h1>Papers and sources</h1><p>The papers and other sources cited for results in the catalogue. Each record links back to the questions it addresses.</p><ul>'+''.join(rows)+'</ul>',None,go)
    page('/simon-watts/','Simon Watts · Combinatorics and Lean 4','Simon Watts, author of the OPAC-038 preprint and curator of the Combinatorics Library.','<small>Researcher profile</small><h1>Simon Watts</h1><p>Simon Watts curates the Combinatorics Library. His research covers symmetric group character tables and the geometry of Miura-ori flip graphs. He uses AI-assisted methods and Lean 4 to develop and check mathematical arguments.</p><div class="paper-actions">'+anchor('https://github.com/SimonRJ','GitHub')+anchor('/lean/','Lean projects')+anchor('/read/','Explained Papers')+'</div><h2>Selected preprints</h2><ul>'+''.join(profile)+'</ul>',{'@type':'ProfilePage','mainEntity':{'@type':'Person','name':'Simon Watts','sameAs':['https://github.com/SimonRJ','https://orcid.org/0009-0008-1527-2953']}})
    items=[]
    updates=[]
    for p in sorted(problems,key=lambda a:a['reviewed'],reverse=True):
        slug=p['id'].lower()
        date=p['reviewed']
        stamp=format_datetime(datetime.fromisoformat(date).replace(tzinfo=timezone.utc),usegmt=True)
        label=p['id']+' · '+p['label']+' · '+p['title']
        url=base+p['page']
        items.append(f'<item><title>{e(label)}</title><link>{url}</link><guid isPermaLink="false">{slug}-{date}</guid><pubDate>{stamp}</pubDate><description>{e(p["explain"])}</description></item>')
        updates.append(f'<li><small>Reviewed {date}</small>'+anchor(p['page'],label)+'<span>'+e(p['explain'])+'</span></li>')
        guide=next((s for s in p['slots'] if s['kind']=='explained' and s.get('href')),None)
        quick=links[p['id']]
        if guide:quick.insert(0,anchor(guide['href'],guide['quick'] if guide.get('quick') else 'Explore the guide →' if guide.get('meta','').startswith('Explanatory guide') else 'Explore interactive paper →'))
        if slug=='opac-038':quick.extend([anchor('/opac-038/lecture.html','Lecture'),anchor('/simon-watts/','Simon Watts')])
        preview=''
        if guide:
            preview='<div class="paper-preview"><strong>'+e(guide['title'])+'</strong><span>'+e(guide.get('meta',''))+'</span></div>'
        if slug=='opac-038':
            preview='<div class="paper-preview"><strong>Fraction of negative entries as n grows</strong><span>Sign row · 50%</span><meter min="0" max="100" value="50">50%</meter><span>Watts’s construction · 55.99%</span><meter min="0" max="100" value="55.993458">55.99%</meter></div>'
        related=[a for a in problems if a!=p and a['topic']==p['topic']]
        related.sort(key=lambda a:a['set']=='six')  # the problems from the literature first
        if not related:related=[a for a in problems if a!=p and a['set']==p['set']]
        extra='<div class="paper-actions">'+''.join(quick)+'</div>'+preview if quick else ''
        more='<div class="paper-more"><strong>'+('Related problems' if related[0]['topic']==p['topic'] else 'From the same collection')+'</strong>'+''.join(anchor(a['page'],a['id']+' · '+a['title']) for a in related[:3])+'</div>'
        extras[p['page']]=(extra,more)
    page('/updates/','Research updates · Combinatorics Library','Latest catalogue reviews, results and open questions.','<small>Combinatorics Library</small><h1>Research updates</h1><p>Dates show when the library reviewed each problem. '+anchor('/feed.xml','Subscribe via RSS')+'</p><ul>'+''.join(updates)+'</ul>')
    (root/'feed.xml').write_text(f'<?xml version="1.0" encoding="UTF-8"?><rss version="2.0"><channel><title>Combinatorics Library · Research updates</title><link>{base}/updates/</link><description>Latest catalogue reviews</description>'+''.join(items)+'</channel></rss>')
    return extras,pages
