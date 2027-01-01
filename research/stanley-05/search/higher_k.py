"""The conjecture for k >= 3 on at most 7 vertices. Needs python-sat and the lists from exhaustive.cpp:
    for n in 4 5 6 7; do ./exhaustive $n 4 x > t3_$n.txt; done; python3 higher_k.py
Every k-fold acyclic complex in the lists is tested with a SAT solver. FAIL would mean a counterexample."""
import sys,itertools
from pysat.solvers import Cadical153
from pysat.card import CardEnc,EncType
import collections
def faces(F): return {frozenset(s) for f in F for r in range(len(f)+1) for s in itertools.combinations(f,r)}
def link(S,t): return {f-t for f in S if t<=f}
def acyc(S):
    by=collections.defaultdict(list)
    for f in S: by[len(f)].append(f)
    p=1000003; rk={}
    for k in by:
        if k==0: continue
        ix={f:i for i,f in enumerate(by[k-1])}; M=[]
        for f in by[k]:
            r={}; 
            for i,x in enumerate(sorted(f)): r[ix[f-{x}]]=(-1)**i%p
            M.append(r)
        piv={}
        for r in M:
            while r:
                c=min(r)
                if c in piv:
                    q=piv[c]; t=r[c]
                    for j,v in q.items():
                        w=(r.get(j,0)-t*v)%p
                        if w: r[j]=w
                        else: r.pop(j,None)
                else:
                    iv=pow(r[c],-1,p); piv[c]={j:v*iv%p for j,v in r.items()}; break
        rk[k]=len(piv)
    return all(len(by[k])==rk.get(k,0)+rk.get(k+1,0) for k in by)
def kfold(S,k): return all(acyc(link(S,f)) for f in S if len(f)<k)
def split(S,k):
    V=set().union(*S); bl=[]
    for f in S:
        for A in itertools.combinations(sorted(V-f),k):
            g=f|set(A)
            if g in S: bl.append((f,g))
    with Cadical153() as s:
        v=len(bl); bot={f:v+1+i for i,f in enumerate(S)}; cov=collections.defaultdict(list)
        for i,(f,g) in enumerate(bl,1):
            s.add_clause([-i,bot[f]])
            for r in range(k+1):
                for A in itertools.combinations(sorted(g-f),r):
                    h=f|set(A); cov[h].append(i)
                    if r: s.add_clause([-i,-bot[h]])
        for h in S:
            c=cov[h]; s.add_clause(c)
            for a,b in itertools.combinations(c,2): s.add_clause([-a,-b])
            for x in h: s.add_clause([-bot[h],bot[h-{x}]])
        return s.solve()
if __name__=='__main__':
    res=collections.Counter(); seen=set()
    for n in (4,5,6,7):
        for l in open('t3_%d.txt'%n):
            if l[0]!='T': continue
            S=frozenset(faces([tuple(x) for x in l.split()[1:]]))
            if S in seen: continue
            seen.add(S); d=max(map(len,S))-1
            for k in range(3,d+2):
                if not kfold(S,k): break
                r=split(S,k); res[n,k,d,r]+=1
                if not r: print('FAIL',k,l)
    for k in sorted(res): print('n,k,dim,splits',k,res[k])
