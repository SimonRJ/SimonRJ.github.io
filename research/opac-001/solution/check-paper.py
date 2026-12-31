from pathlib import Path as P
import re,fitz
aux=P('manuscript/main.aux').read_text()
keys=list(dict.fromkeys(k.strip() for g in re.findall(r'\\citation\{([^}]+)\}',aux) for k in g.split(',')))
refs=re.findall(r'\\bibcite\{([^}]+)\}\{(\d+)\}',aux)
assert refs==[(k,str(i)) for i,k in enumerate(keys,1)] and len(keys)==35
doc=fitz.open('manuscript/main.pdf')
links=[l for p in doc for l in p.get_links() if l.get('nameddest','').startswith('cite.')]
assert {l['nameddest'][5:] for l in links}==set(keys)
assert all(0<=l['page']<len(doc) for l in links)
print(len(keys),'references',len(links),'citation links',keys[:4])
assert not re.search(r'undefined|multiply defined|Overfull|Warning:',P('manuscript/main.log').read_text())
assert '??' not in ''.join(p.get_text() for p in doc)
internal=[l for p in doc for l in p.get_links() if l['kind'] in (1,4)]
assert all(0<=l.get('page',-1)<len(doc) for l in internal)
print(len(doc),'pages',len(internal),'internal links')
