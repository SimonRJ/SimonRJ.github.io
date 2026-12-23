"""Check the crank families A_k and B_k of the OPAC-004 paper on small cases (coloured partitions)."""
import sys; sys.path.insert(0,__file__.rsplit('/',1)[0])
from opac_003 import table, divide
from collections import Counter
TOP=30; M=table(TOP); p=[sum(c.values()) for c in M]
def mul(a,b,top=TOP):
    r=[Counter() for _ in range(top+1)]
    for i,x in enumerate(a):
        for j in range(top+1-i):
            for m,u in x.items():
                if u:
                    for l,v in b[j].items(): r[i+j][m+l]+=u*v
    return r
C=lambda a:[Counter({a*m:v for m,v in c.items() if v}) for c in M]
one=[Counter({0:v}) for v in p]
def family(k,B=False):
    d=k%2; top=(k+d)//2
    a=list(range(top+1,1,-1)) if not B else [top+2]+list(range(top+1,4,-1))+[3,2]
    assert len(a)==top,(a,top)
    r=[Counter({0:1})]+[Counter() for _ in range(TOP)]
    for x in a: r=mul(r,C(x))
    for _ in range((k-d)//2): r=mul(r,one)
    return a,r
def uni(c):
    v=[c[m] for m in range(0,max(c)+1)]; return all(x>=y for x,y in zip(v,v[1:]))
for k,B in ((7,False),(7,True),(8,False)):
    a,r=family(k,B); print('B' if B else 'A',k,'multipliers',a,'not unimodal at sizes',[n for n in range(1,TOP+1) if not uni(r[n])])
    for l in (5,7,11):
        for n in range(15,TOP+1):
            if sum(r[n].values())%l==0:
                q=divide(r[n],1,l); print('  l',l,'size',n,'p_k',sum(r[n].values()),'divides',q is not None,'min',q and min(q.values()))
