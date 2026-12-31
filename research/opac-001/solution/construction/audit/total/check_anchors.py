import sys,re,pypdf,subprocess
from pypdf.generic import IndirectObject
f=sys.argv[1]; r=pypdf.PdfReader(f); idx={p.indirect_reference.idnum:i+1 for i,p in enumerate(r.pages)}
T=[subprocess.run(['pdftotext','-f',str(i),'-l',str(i),'-layout',f,'-'],capture_output=True,text=True).stdout for i in range(1,len(r.pages)+1)]
H=[float(p.mediabox.height) for p in r.pages]
bad=0;n=0
for k,D in r.named_destinations.items():
    pg=idx[D.page.idnum if isinstance(D.page,IndirectObject) else D.page.indirect_reference.idnum]; top=float(D.top or 0)
    m=re.match(r'(theorem|section|subsection|equation|figure|table)\.(?:caption\.)?([A-Z0-9.]+)$',k)
    n+=1
    # an anchor below the text block means that its object moved to the next page
    if m:
        t,l=m.groups()
        pat={'theorem':rf'^\s*(Theorem|Lemma|Proposition|Corollary|Example) {re.escape(l)}\b','section':rf'^\s*{re.escape(l)}\s+\S','subsection':rf'^\s*{re.escape(l)}\s+\S','equation':rf'\({re.escape(l)}\)\s*$','figure':rf'^\s*Figure {l}[:.]','table':rf'^\s*Table {l}[:.]'}[t]
        pages=[i+1 for i,x in enumerate(T) if re.search(pat,x,re.M)]
        if pages and pg not in pages:bad+=1;print('anchor',k,'on',pg,'object on',pages)
        if not pages:print('no text found for',k)
print(n,'destinations',bad,'misplaced')
