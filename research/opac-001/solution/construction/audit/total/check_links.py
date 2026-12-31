import sys,pypdf
from pypdf.generic import IndirectObject
r=pypdf.PdfReader(sys.argv[1]); idx={p.indirect_reference.idnum:i+1 for i,p in enumerate(r.pages)}
nd=r.named_destinations
rows=[]; uris=set(); bad=0
for i,p in enumerate(r.pages,1):
    for a in p.get('/Annots',[]) or []:
        a=a.get_object()
        if a.get('/Subtype')!='/Link':continue
        A=a.get('/A',{}); A=A.get_object() if hasattr(A,'get_object') else A
        if '/URI' in A:uris.add(str(A['/URI']));continue
        d=A.get('/D',a.get('/Dest')); n=str(d)
        if n not in nd:bad+=1;print('missing',i,n);continue
        D=nd[n]; pg=idx[D.page.idnum if isinstance(D.page,IndirectObject) else D.page.indirect_reference.idnum]
        rows.append((i,n,pg,float(D.top or 0)))
print(len(rows),'internal links',bad,'missing',len(uris),'external')
if len(sys.argv)>2:
    for x in rows:
        if sys.argv[2] in x[1]:print(*x)
for u in sorted(uris):print(u)
