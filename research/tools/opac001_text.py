"""OPAC-001: LaTeX source of the published paper -> verbatim reader text.

    python3 research/tools/opac001_text.py PATH/TO/solution/manuscript

Words and formulas are copied, never reworded. Numbers come from the same
counters as LaTeX, page numbers and cross-references are checked against
main.aux, and the prose is compared with main.pdf word by word.
Every block gets a key such as "7.3" (third block of Section 7). The notes in
annotations/opac-001.txt use these keys.
"""
import re, sys, subprocess, html, difflib
from pathlib import Path
import tex2read
from tex2read import Doc, arg, opt, close, E, expand

ROOT = Path(__file__).resolve().parents[2]
FIGS = {}
ENV = {'theorem':'Theorem','lemma':'Lemma','proposition':'Proposition','corollary':'Corollary','example':'Example'}
MATHENV = ('equation','equation*','align','align*','gather','gather*')
ROMAN = ['','I','II','III','IV','V','VI','VII','VIII']


def fold(m):
    """KaTeX has no @{...} columns, no \\S\\S inside \\text and no \\ref."""
    m = re.sub(r'(\\begin\{array\}\{)((?:[^{}]|\{(?:[^{}]|\{[^{}]*\})*\})*)\}', lambda k: k[1]+re.sub(r'@\{(?:[^{}]|\{[^{}]*\})*\}', '', k[2])+'}', m)
    return re.sub(r'\\(toprule|bottomrule|midrule)', r'\\hline', m)


class Paper(Doc):
    def __init__(s, src):
        s.src = src
        t = (src/'main.tex').read_text()
        pre, body = t.split('\\begin{document}')
        body = body.split('\\end{document}')[0]
        body = re.sub(r'\\input\{([\w-]+)\}', lambda m: (src/(m[1]+'.tex')).read_text(), body)
        body, bib = body.split('\\begin{thebibliography}{99}')
        s.after = bib.split('\\end{thebibliography}')[1]
        items = re.split(r'\\bibitem\{([^}]*)\}', bib.split('\\end{thebibliography}')[0])
        s.bib = [x.strip() for x in items[2::2]]
        cites = {k:i+1 for i,k in enumerate(items[1::2])}
        macros = {}
        for k,n,b in re.findall(r'\\newcommand\{\\(\w+)\}(?:\[(\d)\])?\{(.*)\}', pre):
            if k != 'keepstatement': macros[k] = (int(n or 0), b)
        s.title = 'OPAC-001 and Ramanujan’s Partition Congruences:<br>Explicit Bijections, Optimal Rank and Crank Cycles,<br>and Formal Verification'
        super().__init__('opac-001', body, ENV, cites, macros, sec_eq=True)
        s.plainfig = 1
        aux = (src/'main.aux').read_text() if (src/'main.aux').exists() else ''
        s.aux = {k:(n.strip('{}'), p) for k,n,p in re.findall(r'\\newlabel\{([^}@]*)\}\{\{((?:[^{}]|\{[^{}]*\})*)\}\{(\d+)\}', aux)}

    def key(s, kind=''):
        s.count += 1
        k = f'{s.at}.{s.count}'
        s.keys.append([k, kind, ''])
        return k

    def region(s, tag, inner, kind, attrs=''):
        k = s.key(kind); s.keys[-1][2] = inner
        return f'<{tag}{attrs} class="r" data-r="{k}">{inner}</{tag}>\n'

    def run(s):
        for s.final in (0, 1):
            s.sec=s.sub=s.ssub=s.thm=s.eq=s.fig=s.tab=s.part=s.count=0; s.app=False
            s.cur=''; s.curid='S0'; s.at='0'; s.open=[]; s.notes=[]; s.keys=[]; s.secs=[]
            out = s.block(s.body)+s.closesec(0)
        return out

    def label(s, t):
        t = super().label(t); return t

    def inline(s, t):
        # Commands that tex2read does not know.
        o = ''; i = 0; buf = 0
        pat = re.compile(r'\\(texttt|path|paragraph|pageref|cite|S(?![A-Za-z])|smallskip|medskip|bigskip|clearpage|goodbreak|par(?![A-Za-z])|small(?![a-z])|footnotesize|hfill|noindent|begingroup|endgroup|centering|addcontentsline|renewcommand|setlength|maketitle|tableofcontents|linewidth|emph|textbf|textit|textrm|mbox|href|eqref|ref|label|url|hspace\*?|vspace\*?|[\x27"`^=](?=\s*[{\\A-Za-z]))|(?<!\\)\{')
        while True:
            m = pat.search(t, i)
            # Leave formulas to the parent class.
            f = re.compile(r'\\\(|\\\[|(?<!\\)\$').search(t, i)
            if f and (not m or f.start() < m.start()):
                q = f[0]; end = {'\\(':'\\)','\\[':'\\]','$':'$'}[q]
                j = t.index(end, f.end())+len(end)
                while q == '$' and t[i:j].count('\\mbox{$') and False: pass
                o += super().inline(t[i:j]); i = j; continue
            if not m: return o+super().inline(t[i:])
            o += super().inline(t[i:m.start()]); k = m[1]; i = m.end()
            if k is None: j = close(t, i); o += s.inline(t[i:j-1]); i = j; continue
            if k in ('eqref','ref','label','url') or k[0] in 'hv\'"`^=' and k not in ('href','hfill'): j0 = m.start(); a, i = arg(t, i); o += super().inline(t[j0:i]); continue
            if k in ('texttt','path'):
                a, i = arg(t, i); a = re.sub(r'\\([_%#&{}])', r'\1', a).replace('\\allowbreak','').replace('~',' ')
                o += '<code>'+E(a)+'</code>'
            elif k == 'paragraph': a, i = arg(t, i); o += '<strong>'+s.inline(a)+'</strong> '
            elif k in ('emph','textbf','textit','textrm','mbox'):
                a, i = arg(t, i); g = {'emph':'em','textbf':'strong','textit':'em'}.get(k); a = s.inline(a)
                o += f'<{g}>{a}</{g}>' if g else a
            elif k == 'href': a, i = arg(t, i); b, i = arg(t, i); o += f'<a href="{a}" rel="noopener">{s.inline(b)}</a>'
            elif k == 'pageref':
                a, i = arg(t, i); o += f'<a href="#{s.ref(a)[1]}">{s.aux.get(a, ("","?"))[1]}</a>'
            elif k == 'cite':
                q, i = opt(t, i); a, i = arg(t, i); L = []
                for y in a.split(','):
                    n = s.cites[y.strip()]; L.append(f'<a href="#bib.{n}">{n}</a>')
                o += '['+', '.join(L)+(', '+s.inline(q) if q else '')+']'
            elif k == 'S': o += '§'; i += t[i:i+1] == ' '
            elif k == 'addcontentsline':
                for _ in range(3): a, i = arg(t, i)
            elif k in ('renewcommand','setlength'):
                for _ in range(2): a, i = arg(t, i)
            elif k == 'linewidth': s.warn.add('linewidth')

    def paras(s, t):
        o = ''
        t = re.sub(r'\n?\\paragraph\{', r'\n\n\\paragraph{', t)
        for p in re.split(r'\n\s*\n|\\par(?![A-Za-z])', t):
            if not p.strip(): continue
            # A displayed formula is a block of its own.
            for q in re.split(r'(\\\[.*?\\\])', p, flags=re.S):
                if q.startswith('\\['): o += s.display(s.math(fold(q[2:-2]), 1)); continue
                x = s.inline(q.strip())
                if x.strip(): o += s.region('p', x.strip(), 'p')
        return o

    def display(s, x): return s.region('div', x, 'formula', ' role="group"')

    def math(s, t, disp=False):
        return super().math(fold(t), disp)

    def grid(s, b, head=True):
        b = re.sub(r'\\(renewcommand|setlength)\{[^}]*\}\{[^}]*\}', '', b)
        b = re.sub(r'\\multicolumn\{(\d+)\}\{[^}]*\}', r'\\MC{\1}', b)
        b = re.sub(r'\\(cmidrule)(\([^)]*\))?\{[^}]*\}|\\endhead|\\endfirsthead|\\endfoot|\\endlastfoot', '', b)
        rows=[]; d=0; p=0; i=0
        while i < len(b):
            if b.startswith('\\\\', i) and d == 0:
                rows.append(b[p:i]); i += 2; q, i = opt(b, i) if b[i:i+1]=='[' else (None, i); p = i; continue
            if b[i] == '\\':
                m = re.compile(r'\\(begin|end)\{').match(b, i)
                if m: d += 1 if m[1]=='begin' else -1
                i += 2; continue
            d += (b[i]=='{')-(b[i]=='}'); i += 1
        rows.append(b[p:]); o = ''; first = True
        for r in rows:
            rule = bool(re.search(r'\\(midrule|hline)', r))
            r = re.sub(r'\\(toprule|midrule|bottomrule|hline|addlinespace)(\[[^]]*\])?', '', r)
            if not r.strip(): continue
            g = 'th' if first and head else 'td'; first = False; cs = ''
            for c in s.cells(r):
                m = re.match(r'\s*\\MC\{(\d+)\}\{(.*)\}\s*$', c, re.S)
                cs += f'<{g} colspan="{m[1]}">{s.inline(m[2].strip())}</{g}>' if m else f'<{g}>{s.inline(c.strip())}</{g}>'
            o += '<tr'+(' class="rule"' if rule else '')+f'>{cs}</tr>'
        return f'<div class="ptable"><table>{o}</table></div>'

    TOK = re.compile(r'\\(part|section|subsection|subsubsection)(\*?)\{|\\begin\{([a-z]+\*?)\}|\\appendix\b')
    def block(s, t):
        o = ''; i = 0
        hide = lambda m: '\x00'*len(m[0])
        M = re.sub(r'\\\[.*?\\\]|\\\(.*?\\\)', hide, t.replace('\\\\[', '\x01\x01\x01'), flags=re.S)
        here = (s.cur, s.curid)  # LaTeX restores the current label after an environment
        while True:
            s.cur, s.curid = here
            m = s.TOK.search(M, i)
            if not m: return o+s.paras(t[i:])
            o += s.paras(t[i:m.start()])
            if m[0] == '\\appendix': s.app = True; s.sec = 0; i = m.end(); continue
            if m[1]:
                j = close(t, m.end()); title = t[m.end():j-1]; i = j
                ml = re.compile(r'\s*\\label\{([^}]*)\}').match(t, j)
                if m[1] == 'part':
                    o += s.closesec(0); s.part += 1; s.at = 'P'+str(s.part); s.count = 0
                    s.cur, s.curid = ROMAN[s.part], 'part'+str(s.part)
                    o += f'<h2 class="part r" id="{s.curid}" data-r="{s.key("part")}"><small>Part {ROMAN[s.part]}</small>{s.inline(title)}</h2>\n'; s.keys[-1][2] = title
                elif m[2]:
                    o += s.closesec(1); s.open.append(1); s.at = 'guide'; s.count = 0
                    o += f'<section id="guide" class="r" data-r="§guide"><h3>{s.inline(title)}</h3>\n'; s.keys.append(['§guide','section',title])
                else:
                    lv = {'section':1,'subsection':2,'subsubsection':3}[m[1]]
                    o += s.closesec(lv)
                    if lv == 1: s.sec += 1; s.sub = s.ssub = s.thm = s.eq = 0; s.cur = s.S; s.at = s.S; s.count = 0; s.curid = 'S'+s.S
                    elif lv == 2: s.sub += 1; s.ssub = 0; s.cur = f'{s.S}.{s.sub}'; s.curid = f'S{s.S}.{s.sub}'
                    else: s.ssub += 1; s.cur = f'{s.S}.{s.sub}.{s.ssub}'; s.curid = 'S'+s.cur
                    s.open.append(lv); s.keys.append(['§'+s.cur, 'section', title]); s.secs.append((s.cur, title))
                    o += f'<section id="{s.curid}" class="r" data-r="§{s.cur}"><h{lv+2}><span class="num">{s.cur}</span> {s.inline(title)}</h{lv+2}>\n'
                if ml: s.lab[ml[1]] = (s.cur, s.curid); i = ml.end()
                here = (s.cur, s.curid); continue
            env = m[3]; d = 1; j = m.end(); pat = re.compile(r'\\(begin|end)\{'+re.escape(env)+r'\}')
            while d: q = pat.search(t, j); d += 1 if q[1] == 'begin' else -1; j = q.end()
            b = t[m.end():q.start()]; i = j
            if env in s.envs:
                a, k = opt(b, 0); b = b[k:]; s.thm += 1; s.cur = f'{s.S}.{s.thm}'; s.curid = 'T'+s.cur; name = s.envs[env]
                s.last = f'{name} {s.cur}'; s.keys.append([s.last, 'theorem', a or ''])
                b = re.sub(r'^\s*((\\label\{[^}]*\}\s*)+)', lambda k: s.label(k[1]) and '', b)
                o += f'<div class="ltx_theorem{"" if env=="example" else " ltx_plain"} r" id="{s.curid}" data-r="{s.last}"><h6 class="ltx_title ltx_title_theorem">{s.last}{" ("+s.inline(a)+")" if a else ""}.</h6>\n{s.block(b)}</div>\n'
            elif env == 'proof':
                a, k = opt(b, 0); h = s.inline(a).rstrip('.') if a else 'Proof'; n = 'pf '+s.last
                q2 = re.search(r'\\ref\{([^}]*)\}', a or '')
                if q2: n = 'pf Theorem '+s.ref(q2[1])[0]
                elif s.at == '20': n = 'pf 20.41'
                while any(x[0] == n for x in s.keys): n += '+'
                s.keys.append([n, 'proof', a or ''])
                o += f'<div class="ltx_proof r" data-r="{n}"><h6 class="ltx_title ltx_title_proof">{h}.</h6>\n{s.block(b[k:])}<p class="qed" aria-label="End of proof">□</p></div>\n'
            elif env == 'abstract':
                s.at = 'abs'; s.count = 0; s.keys.append(['abstract','abstract',''])
                o += f'<div class="ltx_abstract r" data-r="abstract"><h6 class="ltx_title ltx_title_abstract">Abstract</h6>{s.block(b)}</div>\n'; s.at = '0'; s.count = 0
            elif env == 'enumerate':
                its = re.split(r'\\item(?![a-z])', b)[1:]; o += '<ol>'
                for x in its: o += '<li>'+s.block(x)+'</li>'
                o += '</ol>\n'
            elif env in MATHENV:
                star = env[-1] == '*'; base = env.rstrip('*')
                if base == 'align' and not star:
                    L = []; ids = ''
                    for z in b.split('\\\\'):
                        s.eq += 1; s.cur = f'{s.S}.{s.eq}'; s.curid = 'E'+s.cur; s.label(z)
                        ids += f'<span id="{s.curid}" class="eq-anchor"></span>'; L.append(re.sub(r'\\label\{[^}]*\}', '', z)+f'\\tag{{{s.cur}}}')
                    o += ids+s.display(s.math('\\begin{align}'+'\\\\'.join(L)+'\\end{align}', 1)); continue
                w = {'equation':b,'align':'\\begin{aligned}'+b+'\\end{aligned}','gather':'\\begin{gathered}'+b+'\\end{gathered}'}[base]
                if star: o += s.display(s.math(w, 1))
                else:
                    s.eq += 1; s.cur = f'{s.S}.{s.eq}'; s.curid = 'E'+s.cur; s.label(b)
                    o += f'<span id="{s.curid}" class="eq-anchor"></span>'+s.display(s.math(w+f'\\tag{{{s.cur}}}', 1))
            elif env in ('figure','table'):
                a, k = opt(b, 0) if b[:1] == '[' else (None, 0); b = b[k:]
                k = b.index('\\caption{')+9; e = close(b, k)
                if env == 'figure': s.fig += 1; s.cur = str(s.fig); s.curid = 'F'+s.cur; name = 'Figure '+s.cur
                else: s.tab += 1; s.cur = str(s.tab); s.curid = 'Tab'+s.cur; name = 'Table '+s.cur
                s.label(b); cap = s.inline(re.sub(r'\\label\{[^}]*\}', '', b[k:e-1])); rest = re.sub(r'\\label\{[^}]*\}', '', b[:k-9]+b[e:])
                s.keys.append([name, env, cap]); body = ''
                for f in re.findall(r'\\includegraphics\[[^]]*\]\{(\w+)\.pdf\}', rest): body += s.picture(f, re.sub('<[^>]+>', '', cap))
                for x in re.finditer(r'\\begin\{(tabular\*?|tabularx)\}(.*?)\\end\{\1\}', rest, re.S):
                    z = x[2]
                    if x[1] != 'tabular': _, k2 = arg(z, 0); z = z[k2:]
                    _, k2 = arg(z, 0); body += s.grid(z[k2:])
                extra = re.sub(r'\\begin\{(tabular\*?|tabularx)\}.*?\\end\{\1\}|\\includegraphics\[[^]]*\]\{[^}]*\}', '', rest, flags=re.S)
                extra = s.inline(re.sub(r'\\(renewcommand|setlength)\{[^}]*\}\{[^}]*\}', '', extra)).strip()
                fc = f'<figcaption>{name}: {cap}</figcaption>'
                o += f'<figure id="{s.curid}" class="r" data-r="{name}">{fc+body if env=="table" else body+fc}{"<p>"+extra+"</p>" if extra else ""}</figure>\n'
            elif env in ('tabular','tabularx','tabular*','longtable'):
                z = b
                if env in ('tabularx','tabular*'): _, k = arg(z, 0); z = z[k:]
                _, k = arg(z, 0); z = z[k:]
                o += s.region('div', s.grid(z, '\\toprule' in z or '\\midrule' in z or '\\hline' in z), 'table')
            elif env == 'center': o += s.block(b)
            elif env == 'verbatim': o += s.region('pre', E(b.strip('\n')), 'code')
            else: raise SystemExit('env '+env)

    def picture(s, f, cap):
        name = 'opac-001-'+f
        if s.final:
            out = ROOT/'assets/papers'/(name+'.svg')
            subprocess.run(['pdftocairo', '-svg', str(s.src/(f+'.pdf')), str(out)], check=True)
            w, h = re.search(r'width="([\d.]+)(?:pt)?" height="([\d.]+)', out.read_text()).groups()
            FIGS[f] = (float(w), float(h))
        w, h = FIGS.get(f, (1, 1))
        return f'<img src="../assets/papers/{name}.svg" alt="{html.escape(cap)}" width="{round(w*1.45)}" height="{round(h*1.45)}" loading="lazy">'


def contents(d):
    rows = ''
    for k, kind, title in d.keys:
        if kind == 'part': rows += f'<a class="part" href="#part{k[1:].split(".")[0]}"><b>{ROMAN[int(k[1:].split(".")[0])]} &nbsp; {d.inline(title)}</b><span>{d.toc.get(title.strip(), "")}</span></a>'
        elif kind == 'section' and (k == '§guide' or re.fullmatch(r'§[\dA-Z]+', k)):
            n = k[1:]; rows += f'<a href="#{"guide" if n=="guide" else "S"+n}"><span>{"" if n=="guide" else n+" &nbsp; "}{d.inline(title)}</span><span>{d.toc.get(title.strip(), "")}</span></a>'
    rows += f'<a href="#bib"><span>References</span><span>{d.toc.get("References", "")}</span></a>'
    return '<nav class="paper-contents r" data-r="contents"><strong>Contents</strong>'+rows+'</nav>\n'


def main(folder):
    src = Path(folder); d = Paper(src); body = d.run()
    toc = (src/'main.toc').read_text() if (src/'main.toc').exists() else ''
    d.toc = {}
    for line in toc.splitlines():
        m = re.match(r'\\contentsline \{(?:part|section)\}\{(.*)\}\{(\d+)\}\{', line)
        if m: d.toc[re.sub(r'\\numberline \{[^}]*\}|^[IVX]+\\hspace \{1em\}', '', m[1]).strip()] = m[2]
    # The contents list follows the opening "Two questions".
    i = body.index('<section id="guide"'); body = body[:i]+contents(d)+body[i:]
    refs = ''.join(f'<li class="ltx_bibitem r" id="bib.{n}" data-r="ref{n}">[{n}] {d.inline(re.sub(r"%.*", "", x))}</li>\n' for n, x in enumerate(d.bib, 1))
    out = (f'<h1 class="title">{d.title}</h1>\n<p class="author">Simon Watts</p>\n<p class="date">Preprint, version 2 · 24 December 2026<br>First version 23 December 2026</p>\n{body}'
           f'<section class="ltx_bibliography r" id="bib" data-r="refs"><h3>References</h3><ul class="ltx_biblist">{refs}</ul></section>\n')
    if d.after.strip(): print('AFTER BIB', d.after.strip()[:200])
    # The paper names the repository where its files were first. The words stay; the link leads to where they are now.
    out = out.replace('href="https://github.com/SimonRJ/opac-001/tree/main/solution"', 'href="https://github.com/SimonRJ/simonrj.github.io/tree/main/research/opac-001/solution"')
    (ROOT/'assets/papers/opac-001-text.html').write_text(out)
    bad = [(k, v[0], d.aux[k][0]) for k, v in d.lab.items() if k in d.aux and v[0] != d.aux[k][0]]
    print('blocks', len(d.keys), 'labels', len(d.lab), 'of', len(d.aux), 'wrong numbers', bad, 'warnings', d.warn)
    used, ids = set(re.findall(r'href="#([^"]+)"', out)), set(re.findall(r' id="([^"]+)"', out)); print('dead links', used-ids)
    ks = [k[0] for k in d.keys]; print('duplicate keys', {k for k in ks if ks.count(k) > 1})
    return d, out



KIND = {'p': 'Passage', 'formula': 'Formula', 'section': 'Section', 'proof': 'Proof', 'figure': 'Figure', 'table': 'Table',
        'part': 'Part', 'code': 'Lean code', 'abstract': 'Abstract'}
NAMED = {'front': 'Front page', 'title': 'Title', 'authors': 'Author', 'date': 'Date', 'contents': 'Contents', 'refs': 'References'}
GLOSSARY = [
    (r'\lambda', 'A partition: whole numbers from large to small that add up to $n$.', '1.1'),
    (r'\ell(\lambda)', 'The number of parts of the partition.', '1.2'),
    (r'R(\lambda)', 'The rank: the biggest part minus the number of parts.', '1.2'),
    (r'p', 'The number of hours on the clock. In Parts I and II it is 5 or 7. Later it can be any odd number from 3 on.', '1.3'),
    (r'h', 'Half of $p-1$. So it is 2 for five hours and 3 for seven.', '§6'),
    (r'J', 'The mirror: swap rows and columns of the picture.', '1.3'),
    (r'A_r', 'The group of partitions whose rank leaves remainder $r$ after dividing by $p$.', '1.3'),
    (r'f', 'The rule that solves OPAC-001: one hour forward.', 'Theorem 1.1'),
    (r'\sigma(m)', 'A sign: $+1$ if $m$ is even and $-1$ if $m$ is odd.', '3.6'),
    (r'T(m)', 'The triangular number $\\frac{m(m-1)}{2}$.', '3.6'),
    (r'\mathcal C', 'The cone: grid points where both coordinates are at least 0, or both are negative.', '3.6'),
    (r'Q(a,b)', 'The energy of a point in the cone.', '3.8'),
    (r'D(a,b)', 'The energy of a point on the whole grid.', '3.8'),
    (r's(N)', 'The number of partitions of $N$ that are their own mirror image.', '6.43'),
    (r'W', 'The spread: on each circle take the biggest score minus the smallest, then take the largest of these.', '9.3'),
    (r'\Delta', 'The biggest single jump of the score.', '9.3'),
    (r'V', 'The total of all jumps.', '9.3'),
    (r'B_i', 'A coefficient of the scores after dividing by one perfect circle.', '9.6'),
    (r'd_i', 'How many stretched circles are needed at place $i$.', '9.8'),
]


def safe(k):
    """Keys as they appear in the page. Theorem 1.1 becomes g-theorem-1-1, as in the other readers."""
    return k if re.fullmatch(r'ref\d+|refs|front|title|authors|date|contents|abstract', k) else 'g-'+re.sub(r'\W+', '-', k.replace('§', 's').replace('+', '-2')).strip('-').lower()


def page(folder):
    d, out = main(folder)
    kinds = {k: v for k, v, _ in d.keys}
    order = list(kinds); notes, figures = {}, {}
    for line in (ROOT/'research/tools/annotations/opac-001.txt').read_text().splitlines():
        if not line.strip() or line[0] == '#': continue
        f = [v.strip() for v in line.split('|')]+['']*3
        for k in f[0].split(';'):
            k = k.strip(); k = 'authors' if k == 'author' else k
            kind = NAMED.get(k) or (k.split()[0] if kinds[k] == 'theorem' else KIND[kinds[k]])
            assert k not in notes, k
            notes[k] = {'kind': kind, 'head': f[1], 'say': f[2]} | ({'why': f[3]} if f[3] else {}) | ({'viz': f[4]} if f[4] else {})
    # The graduate-level layer.
    here = ''
    for line in (ROOT/'research/tools/annotations/depth-3.txt').read_text(encoding='utf-8').splitlines():
        if line.startswith('= '): here = line[2:].strip()
        elif here == 'opac-001' and ' :: ' in line and line[0] != '#':
            k, text = line.split(' :: ', 1)
            assert k in notes, k
            notes[k]['deep'] = text
    # The sources say where the paper uses them.
    used = {}
    here = '0'
    for m in re.finditer(r'data-r="([^"]+)"|href="#bib\.(\d+)"', out):
        if m[1]:
            if re.fullmatch(r'[\dA-Z]+\.\d+', m[1]): here = m[1].split('.')[0]
        elif here not in used.setdefault(m[2], []): used[m[2]].append(here)
    for n in range(1, len(d.bib)+1):
        w = ['the introduction' if x == '0' else ('Appendix ' if x.isalpha() else 'Section ')+x for x in used.get(str(n), [])]
        notes[f'ref{n}'] = {'kind': 'Reference', 'head': f'Source {n}', 'say': ('The paper uses this source in '+(' and '.join([', '.join(w[:-1]), w[-1]]) if len(w) > 1 else w[0])+'.') if w else 'A source for further reading.'}
    missing = [k for k in order+['front', 'title', 'authors', 'contents', 'refs'] if k not in notes]
    assert not missing, missing
    names = [safe(k) for k in notes]; assert len(set(names)) == len(names), [n for n in names if names.count(n) > 1]
    viz = (ROOT/'assets/papers/opac-001-viz.js').read_text()
    have = set(re.findall(r"(?:steps|widget)\('(\w+)'", viz)) | set(re.findall(r"\['(\w+Lab)'", viz))
    for k, x in notes.items():
        if 'viz' in x: assert x['viz'] in have, x['viz']; figures.setdefault(x['viz'], safe(k))
    print('pictures', len(figures), 'not used', have-set(figures))
    out = re.sub(r'data-r="([^"]+)"', lambda m: f'data-r="{safe(m[1])}"', out)
    out = out.replace('<p class="date">', '<p class="date r" data-r="date">', 1)
    plain = lambda s: html.unescape(re.sub('<[^>]+>', '', d.inline(s)))
    road, part = [['front', 'Front page', 'Title and author'], ['abstract', 'Abstract', 'In two paragraphs'], [safe('§guide'), 'Guide to the main results', 'A map']], ''
    for k, kind, title in d.keys:
        if kind == 'part': part = 'Part '+ROMAN[int(k[1:].split('.')[0])]
        elif kind == 'section' and re.fullmatch(r'§[\dA-Z]+', k): road.append([safe(k), k[1:]+'. '+plain(title), 'Appendix' if k[1:].isalpha() else part])
    road.append(['refs', 'References', '34 sources'])
    import json, hashlib
    v = lambda f: hashlib.sha256((ROOT/'assets'/f).read_bytes()).hexdigest()[:10]
    data = {'id': 'opac-001', 'regions': True, 'pictures': True, 'skip': ['partition', 'sorting'], 'source': '', 'redirect': {},
            'roadmap': road, 'glossary': [[a, b.replace('\\\\', '\\'), safe(c)] for a, b, c in GLOSSARY], 'figures': figures, 'x': {safe(k): x for k, x in notes.items()}}
    for g in data['glossary']: assert g[2] in data['x'], g
    css = ''.join(f'<link rel="stylesheet" href="../assets/{f}?v={v(f)}">\n' for f in ['katex/katex.min.css', 'reader.css', 'formula.css', 'visual-guide.css', 'papers/native.css', 'papers/labs.css', 'papers/opac-001.css'])
    js = ''.join(f'<script src="../assets/{f}?v={v(f)}" defer></script>\n' for f in ['papers/labs.js', 'papers/labs-plan.js', 'papers/inline.js', 'formula.js', 'papers/written.js', 'papers/opac-001-viz.js', 'visual-guide.js', 'katex/katex.min.js', 'katex/contrib/auto-render.min.js', 'papers/purify.min.js', 'papers/native.js'])
    lede = 'How can a partition find its own partner in the next rank class, and how far must the ranks jump on the way? This is the full paper, word for word. Hover over a sentence or a formula, or tap it, and the explanation opens beside it, often with a picture you can move.'
    title = 'OPAC-001 and Ramanujan’s Partition Congruences'
    text = f"""<!doctype html>
<html lang="en-AU"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1">
<title>{title} · OPAC-001 paper, explained</title>
<meta name="description" content="The full OPAC-001 paper by Simon Watts, word for word. Every passage and formula opens a plain explanation, and many open an interactive picture.">
<meta name="theme-color" content="#ffffff">
<link rel="icon" href="../assets/icon.svg" type="image/svg+xml">
<link rel="preload" href="../assets/fonts/bricolage-latin.woff2" as="font" type="font/woff2" crossorigin>
<link rel="preload" href="../assets/fonts/inter-latin.woff2" as="font" type="font/woff2" crossorigin>
{css}{js}</head>
<body class="long">
<a class="skip" href="#paper">Skip to the paper</a>
<header class="top">
 <a class="brand" href="../problems/opac-001.html"><img src="../assets/logo.svg" alt="Combinatorics Library" width="163" height="30"></a>
 <span class="crumb">OPAC-001 · Research paper, explained</span>
</header>

<section class="intro">
 <p class="kicker">Read the real paper</p>
 <h1>{title}</h1>
 <p class="lede">{lede}</p>
 <div class="tools">
  <button disabled class="btn primary" id="start">Walk me through it</button>
  <button disabled class="btn" id="labels" aria-pressed="false">Show the parts</button>
  <button disabled class="btn" id="glossBtn" aria-expanded="false" aria-controls="gloss">Symbols</button>
  <select disabled aria-label="Jump to illustration" class="btn" id="figures"><option value="">Illustrations</option></select>
  <a target="_blank" rel="noopener" href="https://github.com/SimonRJ/simonrj.github.io/blob/main/research/opac-001/solution/manuscript/main.pdf">Original PDF ↗</a>
 </div>
 <nav class="roadmap" aria-label="How the paper is built" id="roadmap"></nav>
 <div class="progress" aria-live="polite"><span class="bar"><i id="pbar"></i></span><span id="ptext">0 of 0 parts explored</span></div>
</section>

<aside class="gloss" id="gloss" hidden aria-label="Symbols used in the paper"><div class="gloss-in" id="glossList"></div></aside>

<div class="reader">
 <article class="sheet" id="paper" tabindex="-1">
  <p class="copynote">The full text of the paper by Simon Watts, reproduced from <a href="https://github.com/SimonRJ/simonrj.github.io/tree/main/research/opac-001/solution/manuscript" target="_blank" rel="noopener">the published source</a> (preprint, version 2, 24 December 2026, also on Hexagon as <a href="https://hexagonmath.org/2612.06793v2" target="_blank" rel="noopener">hexagon:2612.06793v2</a>) under <a href="https://creativecommons.org/licenses/by/4.0/" target="_blank" rel="noopener">CC BY 4.0</a>. Changes: the paper is set as a web page, so line breaks and page breaks differ and figures stand where they are placed in the source. The explanations, pictures and activities beside it belong to this library and are not part of the paper. It has not been peer reviewed. The author also runs this library.</p>
  <p id="loading" role="status">Preparing the paper…</p>
  <div id="transcript">{out}</div>
 </article>
 <aside class="panel" id="panel" aria-label="Explanation" aria-live="polite"><div class="panel-in" id="panelIn"></div></aside>
</div>
<footer class="foot"><a href="../problems/opac-001.html#research">Back to OPAC-001</a> · <a target="_blank" rel="noopener" href="https://github.com/SimonRJ/simonrj.github.io/raw/main/research/opac-001/solution/manuscript/main.pdf">Original paper ↗</a></footer>
<script type="application/json" id="paper-data">{json.dumps(data, ensure_ascii=False, separators=(',', ':')).replace('</', '<\\/')}</script>
</body></html>
"""
    (ROOT/'read/opac-001.html').write_text(text)
    print('page', len(text), 'notes', len(notes))


if __name__ == '__main__': page(sys.argv[1])
