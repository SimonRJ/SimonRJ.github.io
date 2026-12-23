"""LaTeX (as published by the journal) -> reader HTML. Text and formulas are copied, never reworded."""
import re,html,subprocess,sys
from pathlib import Path
E=lambda s:html.escape(s,quote=False)
def close(s,i,o='{',c='}'):
    d=1
    while d:
        ch=s[i]
        if ch=='\\': i+=2; continue
        d+=(ch==o)-(ch==c); i+=1
    return i
def arg(s,i):
    while i<len(s) and s[i] in ' \n\t': i+=1
    if s[i]=='{': j=close(s,i+1); return s[i+1:j-1],j
    if s[i]=='\\': m=re.compile(r'\\([A-Za-z]+|.)').match(s,i); return m[0],m.end()
    return s[i],i+1
def opt(s,i):
    m=re.compile(r'[ \t]*\n?[ \t]*\[').match(s,i)
    if not m: return None,i
    d=0; j=m.end()
    while True:
        if s[j]=='\\': j+=2; continue
        if s[j]=='{': d+=1
        if s[j]=='}': d-=1
        if s[j]==']' and d==0: return s[m.end():j],j+1
        j+=1
def expand(t,macros):
    for _ in range(4):
        for k,(n,b) in macros.items():
            pat=re.compile(re.escape('\\'+k)+r'(?![A-Za-z])'); out='';p=0
            while True:
                m=pat.search(t,p)
                if not m: break
                out+=t[p:m.start()]; i=m.end(); A=[]
                for _k in range(n): a,i=arg(t,i); A.append(a)
                r=b
                for q,a in enumerate(A,1): r=r.replace('#%d'%q,a)
                if n==0 and re.search(r'[A-Za-z]$',r) and re.search(r'\\[A-Za-z]+$',r) and re.match(r'[A-Za-z]',t[i:i+1] or ' '): r+=' '
                if n==0 and re.match(r'\\[A-Za-z]+$',r) and t[i:i+1].isalpha(): r+=' '
                out+=r; p=i
            t=out+t[p:]
    return t
class Doc:
    def __init__(s,slug,body,envs,cites,macros,pre='',images=None,sec_eq=False,tail=''):
        s.slug=slug; s.envs=envs; s.cites=cites; s.sec_eq=sec_eq
        s.body=expand(re.sub(r'(?<!\\)%.*','',body),macros); s.lab={}; s.pre=pre; s.alts=images or []; s.warn=set()
    def run(s):
        for s.final in (0,1):
            s.sec=s.sub=s.ssub=s.thm=s.eq=s.fig=0; s.app=False; s.cur=''; s.img=0; s.open=[]; s.imgs=[]; s.notes=[]
            out=s.block(s.body)+s.closesec(0)
        return out
    S=property(lambda s: chr(64+s.sec) if s.app else str(s.sec))
    def ref(s,k):
        if s.final and k not in s.lab: s.warn.add('ref '+k)
        return s.lab.get(k,('?','' ))
    def label(s,t): 
        for k in re.findall(r'\\label\{([^}]*)\}',t): s.lab[k]=(s.cur,s.curid)
        return re.sub(r'\s*\\label\{[^}]*\}','',t)
    def closesec(s,l):
        o=''
        while s.open and s.open[-1]>=l: s.open.pop(); o+='</section>\n'
        return o
    def math(s,t,disp=False):
        t=re.sub(r'\\label\{[^}]*\}','',t)
        t=re.sub(r'\\eqref\{([^}]*)\}',lambda m:'('+s.ref(m[1])[0]+')',t); t=re.sub(r'\\ref\{([^}]*)\}',lambda m:s.ref(m[1])[0],t)
        t=re.sub(r'\\qedhere|\\ds(?![A-Za-z])|\\allowdisplaybreaks','',t).strip()
        t=re.sub(r'\\lneq(?![a-zA-Z])',r'\\lneq',t).replace('\\varnothing ','\\varnothing ')
        t=re.sub(r'\n\s*\n','\n',t)
        a,b=('\\[','\\]') if disp else ('\\(','\\)')
        return f'<span class="math {"display" if disp else "inline"}">{a}{E(t)}{b}</span>'
    def image(s,src,alt=None):
        s.img+=1; n=s.img; alt=alt or (s.alts[n-1] if n<=len(s.alts) else 'MISSING')
        if alt=='MISSING': s.warn.add('alt %d'%n)
        name=f'{s.slug}-fig{n}'
        crop=re.fullmatch(r'\s*CROP(\d+)\s*',src)
        if s.final and crop:
            Path(name+'.svg').write_text(Path(f'crop{crop[1]}.svg').read_text())
            w,h=re.search(r'width="([\d.]+)(?:pt)?" height="([\d.]+)',Path(name+'.svg').read_text()).groups(); s.imgs.append(name); wh=f' width="{round(float(w)*1.5)}" height="{round(float(h)*1.5)}"'
        elif s.final:
            src=re.sub(r'\\label\{[^}]*\}','',src)
            Path(name+'.tex').write_text(r'\documentclass[border=2pt,varwidth=17cm]{standalone}\usepackage[T1]{fontenc}\usepackage{lmodern,mathtools,amssymb,xcolor,tikz,tikz-cd,ytableau}'+s.pre+r'\begin{document}\noindent '+src+r'\end{document}')
            r=subprocess.run(['pdflatex','-interaction=nonstopmode','-halt-on-error',name+'.tex'],capture_output=True,text=True)
            if r.returncode: print(r.stdout[-1500:]); raise SystemExit(name)
            subprocess.run(['pdftocairo','-svg',name+'.pdf',name+'.svg'],check=True)
            w,h=re.search(r'width="([\d.]+)(?:pt)?" height="([\d.]+)',Path(name+'.svg').read_text()).groups()
            s.imgs.append(name); wh=f' width="{round(float(w)*1.45)}" height="{round(float(h)*1.45)}"'
        else: wh=''
        return f'<img src="../assets/papers/{name}.svg" alt="{html.escape(alt)}"{wh} loading="lazy">'
    def inline(s,t):
        o='';i=0
        while i<len(t):
            c=t[i]
            if t.startswith('$$',i): j=t.index('$$',i+2); o+=s.math(t[i+2:j],1); i=j+2
            elif c=='$':
                j=i+1;d=0
                while not(t[j]=='$' and d==0):
                    if t[j]=='\\': j+=2; continue
                    d+=(t[j]=='{')-(t[j]=='}'); j+=1
                m=t[i+1:j]; o+=s.image('$'+m+'$') if re.search(r'ytableau|ydiagram|\\young',m) else s.math(m); i=j+1
            elif c=='\\':
                m=re.compile(r'\\([A-Za-z]+\*?|.|\n)',re.S).match(t,i); k=m[1]; i=m.end()
                if k in('(','['):
                    j=t.index('\\)' if k=='(' else '\\]',i); m=t[i:j]; i=j+2
                    o+='<span class="figure-line">'+s.image('$\\displaystyle '+m+'$')+'</span>' if re.search(r'ytableau|ydiagram|\\young',m) else s.math(m,k=='[')
                elif k in('emph','textit','textbf','underline','textrm','text','textsc','textnormal','mbox','ensuremath','bfseries_'):
                    a,i=arg(t,i); tag={'emph':'em','textit':'em','textbf':'strong','underline':'u'}.get(k); a=s.inline(a); o+=f'<{tag}>{a}</{tag}>' if tag else a
                elif k in('ref','eqref'):
                    a,i=arg(t,i); n,h=s.ref(a); x=f'<a href="#{h}">{n}</a>'; o+=x if k=='ref' else f'({x})'
                elif k in('cite','cites'):
                    q,i=opt(t,i); a,i=arg(t,i); L=[]
                    for y in a.split(','):
                        y=y.strip()
                        if y not in s.cites: s.warn.add('cite '+y)
                        L.append(s.cites.get(y,0))
                    L=sorted(L) if len(L)>1 else L
                    o+='['+', '.join(f'<a href="#bib.{n}">{n}</a>' for n in L)+(', '+s.inline(q) if q else '')+']'
                elif k=='label': a,i=arg(t,i); s.lab[a]=(s.cur,s.curid)
                elif k in('resp','ie','eg'): o+={'resp':'resp.','ie':'i.e.','eg':'e.g.'}[k]
                elif k in('hspace','vspace','hspace*','vspace*','ytableausetup','noindent_'): a,i=arg(t,i); o+=' ' if k[0]=='h' else ''
                elif k in('noindent','centering','medskip','smallskip','bigskip','qedhere','allowbreak','small','qed','maketitle','em_'): pass
                elif k in('qquad','quad',' ','\n',',',';'): o+=' '
                elif k in('ldots','dots'): o+='…'
                elif k=='\\': q,i=opt(t,i); o+='<br>'
                elif k in"'`\"cHvu=^~" and k not in('~',):
                    a,i=arg(t,i); import unicodedata
                    a={'\\i':'ı'}.get(a,a); o+=unicodedata.normalize('NFC',a+{"'":'\u0301','`':'\u0300','"':'\u0308','H':'\u030b','c':'\u0327','v':'\u030c','u':'\u0306','=':'\u0304','^':'\u0302'}[k])
                elif k in('rm','it','bf','sl') : pass
                elif k.isdigit(): o+=' '+k
                elif k in'%&#_{}$': o+=E(k)
                elif k=='-': o+='\u00ad'
                elif k=='S': o+='§'; i+=(t[i:i+1]==' ')
                elif k=='footnote':
                    a,i=arg(t,i); s.notes.append(s.inline(a)); n=len(s.notes); o+=f'<sup><a href="#fn{n}" id="fnref{n}">{n}</a></sup>'
                elif k=='url': a,i=arg(t,i); o+=f'<a href="{a}">{E(a)}</a>'
                elif k=='href': a,i=arg(t,i); b,i=arg(t,i); o+=f'<a href="{a}">{s.inline(b)}</a>'
                elif k=='parbox': q,i=opt(t,i); a,i=arg(t,i); a,i=arg(t,i); o+=s.inline(a)
                else: s.warn.add('cmd \\'+k)
            elif c=='{':
                j=close(t,i+1); a=t[i+1:j-1]; m=re.match(r'\s*\\(em|it|bf|rm|small)\b\s*',a)
                x=s.inline(a[m.end():] if m else a); g={'em':'em','it':'em','bf':'strong'}.get(m[1]) if m else None
                o+=f'<{g}>{x}</{g}>' if g else x; i=j
            elif c=='}': s.warn.add('stray }'); i+=1
            elif c=='~': o+='&nbsp;'; i+=1
            elif t.startswith('``',i): o+='“'; i+=2
            elif t.startswith("''",i): o+='”'; i+=2
            elif c=='`': o+='‘'; i+=1
            elif c=="'": o+='’'; i+=1
            elif t.startswith('---',i): o+='—'; i+=3
            elif t.startswith('--',i): o+='–'; i+=2
            else: o+=E(c); i+=1
        return o
    def paras(s,t):
        o=''
        for p in re.split(r'\n\s*\n|\\par(?![A-Za-z])',t):
            if p.strip():
                x=s.inline(p.strip())
                if x.strip(): o+=f'<p>{x}</p>\n'
        return o
    def cells(s,row):
        out=[];d=0;p=0;i=0
        while i<len(row):
            if row[i]=='\\': i+=2; continue
            d+=(row[i]=='{')-(row[i]=='}')
            if row[i]=='&' and d==0: out.append(row[p:i]); p=i+1
            i+=1
        return out+[row[p:]]
    def table(s,b):
        rows=[];d=0;p=0;i=0;v=0
        while i<len(b):
            if b.startswith('\\\\',i) and d==0: rows.append(b[p:i]); i+=2; q,i=opt(b,i); p=i; continue
            if b[i]=='\\':
                m=re.compile(r'\\(begin|end)\{').match(b,i)
                if m: d+=1 if m[1]=='begin' else -1
                i+=2; continue
            d+=(b[i]=='{')-(b[i]=='}'); i+=1
        rows.append(b[p:]); o=''
        for r in rows:
            r=r.replace('\\hline','')
            if r.strip(): o+='<tr>'+''.join(f'<td>{s.inline(c.strip())}</td>' for c in s.cells(r))+'</tr>'
        return f'<div class="ltx_table"><table>{o}</table></div>\n'
    TOK=re.compile(r'\\(section|subsection|subsubsection)\*?\{|\\begin\{([a-z]+\*?)\}|\\appendix\b')
    def block(s,t):
        o='';i=0
        hide=lambda m:'\x00'*len(m[0])
        M=re.sub(r'\\\[.*?\\\]|\\\(.*?\\\)|(?<!\\)\$\$.*?\$\$|(?<!\\)\$(?:[^$\\{}]|\\.|\{(?:[^{}]|\{(?:[^{}]|\{[^{}]*\})*\})*\})*\$',hide,t.replace('\\\\[','\x01\x01\x01'),flags=re.S)
        while True:
            m=s.TOK.search(M,i)
            if not m: return o+s.paras(t[i:])
            env=m[2]
            head=t[i:m.start()]
            o+=s.paras(head)
            if m[0]=='\\appendix': s.app=True; s.sec=0; s.thm=0; i=m.end(); continue
            if m[1]:
                j=close(t,m.end()); title=t[m.end():j-1]; lv={'section':1,'subsection':2,'subsubsection':3}[m[1]]
                o+=s.closesec(lv)
                if lv==1: s.sec+=1; s.fig=0 if s.sec_eq else s.fig; s.sub=s.ssub=0; s.thm=0; s.eq=0 if s.sec_eq else s.eq; s.cur=s.S; s.curid=('A' if s.app else 'S')+str(s.sec)
                elif lv==2: s.sub+=1; s.ssub=0; s.cur=f'{s.S}.{s.sub}'; s.curid=f'{"A" if s.app else "S"}{s.sec}.SS{s.sub}'
                else: s.ssub+=1; s.cur=f'{s.S}.{s.sub}.{s.ssub}'; s.curid=f'S{s.sec}.SS{s.sub}.SSS{s.ssub}'
                s.open.append(lv); n=s.cur; t2=s.inline(s.label(title)); ml=re.compile(r'\s*((\\label\{[^}]*\}\s*)+)').match(t,j)
                if ml: s.label(ml[1]); j=ml.end()
                pre='Appendix ' if s.app and lv==1 else ''
                o+=f'<section id="{s.curid}"><h{lv+1}>{pre}{n}. {t2}</h{lv+1}>\n'; i=j; continue
            # find matching end
            d=1;j=m.end();pat=re.compile(r'\\(begin|end)\{'+re.escape(env)+r'\}')
            while d: q=pat.search(t,j); d+=1 if q[1]=='begin' else -1; j=q.end()
            b=t[m.end():q.start()]; i=j
            if env in s.envs:
                name,numbered=s.envs[env]; a,k=opt(b,0); b=b[k:]
                if a is None and re.match(r'\s*\{',b): a,k=arg(b,0); b=b[k:]; a='@'+a
                if numbered: s.thm+=1; s.cur=f'{s.S}.{s.thm}'; s.curid=f'{"A" if s.app else "S"}{s.sec}.Thm{s.thm}'
                b0=b; b=re.sub(r'^\s*((\\label\{[^}]*\}\s*)+)',lambda k:s.label(k[1]) and '',b)
                h=f'{name} {s.cur}'
                if a:
                    raw=a[0]=='@'; a=a.lstrip('@'); x=s.inline(a); h+=f'. {x}' if raw and x.startswith('[') else f' {x}' if x.startswith('(') else f' ({x})'
                cid=s.curid; mm=re.match(r'\s*(\\cite(?:\[[^\]]*\](?=\{))?\{[^}]*\})',b) or re.match(r'\s*(\\cite\[.*?\]\{[^}]*\})',b)
                h+='.'
                if mm and numbered: h+=' '+s.inline(mm[1]); b=b[mm.end():]
                sv=(s.cur,s.curid); b=re.sub(r'^\s*((\\label\{[^}]*\}\s*)+)',lambda k:s.label(k[1]) and '',b)
                kind='' if name in('Definition','Example','Remark','Observation') else ' ltx_plain'
                o+=f'<div class="ltx_theorem{kind}" id="{cid}"><h6 class="ltx_title ltx_title_theorem">{h if not h.endswith("].") else h[:-1]}</h6>\n{s.block(b)}</div>\n'; s.cur,s.curid=sv if 0 else (s.cur,s.curid)
            elif env=='proof':
                a,k=opt(b,0); h=s.inline(a).rstrip('.') if a else 'Proof'
                o+=f'<div class="ltx_proof"><h6 class="ltx_title ltx_title_proof">{h}.</h6>\n{s.block(b[k:])}<p class="qed" aria-label="End of proof">□</p></div>\n'
            elif env in('itemize','enumerate'):
                tag='ul' if env=='itemize' else 'ol'; k=0; a,k=opt(b,0); b=b[k:]
                its=[];d=0;p=None;z=0
                for q in re.finditer(r'\\(begin|end)\{(?:itemize|enumerate)\}|\\item(?![a-z])',b):
                    if q[0]=='\\item':
                        if d==0:
                            if p is not None: its.append(b[p:q.start()])
                            p=q.end()
                    else: d+=1 if q[1]=='begin' else -1
                its.append(b[p:]); o+=f'<{tag}>'
                for n,x in enumerate(its,1):
                    a,k=opt(x,0) if re.match(r'\s*\[',x) else (None,0)
                    lab=re.findall(r'\\label\{([^}]*)\}',x)
                    for y in lab:
                        if tag=='ol' and y not in s.lab: s.lab[y]=(a or str(n),s.curid)
                    x=s.block(x[k:]); lead=f'{s.inline(a)} ' if a else ''
                    st=' style="list-style:none"' if a else ''
                    o+=f'<li{st}>{x.replace("<p>","<p>"+lead,1)}</li>'
                o+=f'</{tag}>\n'
            elif env in('equation','equation*','align','align*','gather*','gather','multline','multline*','alignat*'):
                star=env[-1]=='*'; base=env.rstrip('*')
                if base=='align' and not star and b.count('\\\\')>0 and '\\nonumber' not in b: 
                    L=[]
                    for line in b.split('\\\\'):
                        s.eq+=1; s.cur=(f'{s.S}.' if s.sec_eq else '')+str(s.eq); s.curid='E'+s.cur; s.label(line); L.append(line+f'\\tag{{{s.cur}}}')
                    o+=f'<p>{s.math(chr(92)+"begin{align}"+chr(92)*2+"@@".join(L)+chr(92)+"end{align}",1)}</p>\n'.replace(chr(92)*2+'@@',chr(92)*2).replace('@@',chr(92)*2); continue
                wrap={'equation':b,'align':'\\begin{aligned}'+b+'\\end{aligned}','gather':'\\begin{gathered}'+b+'\\end{gathered}','multline':'\\begin{gathered}'+b+'\\end{gathered}'}[base]
                wrap=wrap.replace('\\nonumber','')
                if star: o+=f'<p>{s.math(wrap,1)}</p>\n'
                else:
                    s.eq+=1; s.cur=(f'{s.S}.' if s.sec_eq else '')+str(s.eq); s.curid='E'+s.cur; s.label(b)
                    o+=f'<table class="ltx_eqn_table numbered" id="{s.curid}"><tbody><tr><td class="ltx_align_center">{s.math(wrap,1)}</td><td class="ltx_align_right"><span class="ltx_tag ltx_tag_equation">({s.cur})</span></td></tr></tbody></table>\n'
            elif env in('center','figure'):
                a,k=opt(b,0); b=b[k:]
                if env=='figure':
                    s.fig+=1; s.cur=f'{s.S}.{s.fig}' if s.sec_eq and not getattr(s,'plainfig',0) else str(s.fig); s.curid=f'F{s.fig}'; k=b.index('\\caption{')+9; e=close(b,k); cap=s.inline(s.label(b[k:e-1])); s.label(b)
                    src=b[:k-9].replace('\\centering','').strip()
                    o+=f'<figure id="{s.curid}">{s.image(src)}<figcaption>Figure {s.cur}. {cap}</figcaption></figure>\n'
                elif re.search(r'ytableau|ydiagram|\\young|tikz',b): o+=f'<figure class="plain">{s.image(re.sub(r"\\vspace\{[^}]*\}","",b))}</figure>\n'
                else: o+=f'<div class="ltx_align_center">{s.block(b)}</div>\n'
            elif env=='tabular':
                a,k=opt(b,0); a,k=arg(b,k); o+=s.table(b[k:])
            else: raise SystemExit('env '+env)
def finish(d,title,authors,abstract,refs,ack='',extra=''):
    out=d.run(); absx=''.join(f'<p>{d.inline(p.strip())}</p>' for p in re.split(r'\n\s*\n',abstract.strip()))
    r=''.join(f'<li class="ltx_bibitem" id="bib.{n}"><p>[{n}] {x}</p></li>\n' for n,x in enumerate(refs,1))
    h=f'<h1 class="ltx_title ltx_title_document">{title}</h1>\n<div class="ltx_authors">{authors}</div>\n<div class="ltx_abstract"><h6 class="ltx_title ltx_title_abstract">Abstract</h6>{absx}</div>\n{out}'
    if d.notes: h+='<section id="footnotes"><h2>Footnotes</h2><ol>'+''.join(f'<li id="fn{n}"><p>{x}</p></li>' for n,x in enumerate(d.notes,1))+'</ol></section>\n'
    if ack: h+=f'<section id="ack"><h2>Acknowledgements</h2><p>{ack}</p></section>\n'
    h+=extra+f'<section class="ltx_bibliography" id="bib"><h2 class="ltx_title_bibliography">References</h2><ul class="ltx_biblist">{r}</ul></section>\n'
    bad=[x for x in d.warn]; print(d.slug,'warnings',bad,'images',len(d.imgs),'eq',d.eq)
    used=set(re.findall(r'href="#([^"]+)"',h)); ids=set(re.findall(r' id="([^"]+)"',h)); print('dead links',used-ids)
    Path(d.slug+'.html').write_text(h); return h
