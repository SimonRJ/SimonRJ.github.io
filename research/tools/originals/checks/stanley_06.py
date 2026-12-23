"""Recompute the numbers and the finite searches on the Stanley-06 page."""
from itertools import combinations
import sys
sys.setrecursionlimit(10000)
S=lambda s:frozenset(s)
X=[S(f) for f in '1249 1269 1569 1589 1489 1458 1457 4578 1256 0125 0256 0123 1234 1347'.split()]
A=[S(f) for f in '026 023 234 347 478'.split()]
def close(fs): return {S(c) for f in fs for k in range(len(f)+1) for c in combinations(sorted(f),k)}
def fvec(c,n=5): return [sum(len(s)==k for s in c) for k in range(n)]
from math import comb
def hvec(f): d=len(f)-1; return [sum((-1)**(k-i)*comb(d-i,k-i)*f[i] for i in range(k+1)) for k in range(d+1)]
CX,CA=close(X),close(A); Q=CX-CA
show=lambda s:''.join(sorted(s,key=str)) or '∅'
print('f X,A,Q',fvec(CX),fvec(CA),fvec(Q),'h',hvec(fvec(CX)),hvec(fvec(CA)),hvec(fvec(Q)),'faces of A',len(CA))
print('A induced:',CA=={s for s in CX if s<=S('0234678')},'min faces of Q',sorted(show(s) for s in Q if not any(t<s for t in Q)))
def shelling(fs):
    seen=set();R=[]
    for f in fs:
        new=[s for s in close([f]) if s not in seen];m=[s for s in new if not any(t<s for t in new)]
        if len(m)!=1:return None
        R.append(show(m[0]));seen|=set(new)
    return R
print('shellings',shelling(X),shelling(A))
tau=str.maketrans('072468','704286')
print('tau is a symmetry:',{S(show(f).translate(tau)) for f in X}==set(X),[ (show(f),''.join(sorted(show(f).translate(tau)))) for f in A])
def solve(faces,facets,count=False,limit=10**7):
    """Exact cover by intervals [R,F], one for each facet."""
    faces=set(faces);nodes=[0];sols=[0]
    opts={F:[(R,frozenset(s for s in close([F]) if s>=R)) for R in close([F]) if R in faces] for F in facets}
    opts={F:[(R,I) for R,I in o if I<=faces] for F,o in opts.items()}
    own={s:[F for F in facets if s<=F] for s in faces}
    def go(left,cov,sol):
        nodes[0]+=1
        if nodes[0]>limit: raise RuntimeError('limit')
        if not left: 
            if len(cov)==len(faces):
                sols[0]+=1;return sol
            return None
        avail={F:[(R,I) for R,I in opts[F] if not(I&cov)] for F in left}
        if any(not a for a in avail.values()):return None
        best=None
        for s in faces-cov:
            o=[(F,R,I) for F in own[s] if F in left for R,I in avail[F] if s in I]
            if best is None or len(o)<len(best):best=o
            if not o:return None
            if len(o)==1:break
        for F,R,I in best:
            r=go(left-{F},cov|I,sol+[(R,F)])
            if r and not count:return r
        return None
    r=go(frozenset(facets),frozenset(),[]);return r,nodes[0],sols[0]
r=solve(Q,X);print('Q partition:',r)
def glue(n):
    out=[]
    for c in range(n): out+=[S((v if v in '0234678' else v+'abc'[c]) for v in f) for f in X]
    return out
for n in (2,3):  # C3 is ruled out by the proof on the page, so only its counts are recomputed
    fs=glue(n);c=close(fs);print('C',n,fvec(c),hvec(fvec(c)))
    if n==3:break
    try:
        r=solve(c,fs);print(' search nodes',r[1],'found' if r[0] else 'no partition')
        if r[0]:
            for R,F in r[0]:print('  [',' '.join(sorted(R)) or '∅','|',' '.join(sorted(F)),']')
    except RuntimeError as e:print(' stopped at limit')
    sys.stdout.flush()
Xp=[S(f) for f in '1589 1489 1458 1457 4578'.split()];Ap=[S(f) for f in '489 589 578 157'.split()]
Qp=close(Xp)-close(Ap);print('Q′',fvec(Qp),solve(Qp,Xp),shelling(Xp),shelling(Ap),sorted(map(show,Qp),key=lambda s:(len(s),s)))
bd=[t for t in Q if len(t)==3 and sum(t<f for f in X)==1];print('outer triangles of Q',sorted(map(show,bd)))
print({e:[show(f) for f in X if S(e)<=f] for e in ['148','458','45','57','489','157','5']})
print('chromatic >4 for X edges:',end=' ')
E=[tuple(sorted(s)) for s in CX if len(s)==2];V='0123456789'
def colour(k):
    c={}
    def go(i):
        if i==10:return True
        for x in range(k):
            if all(c.get(b if a==V[i] else a)!=x for a,b in E if V[i] in (a,b)):
                c[V[i]]=x
                if go(i+1):return True
                del c[V[i]]
        return False
    return go(0)
print(not colour(4))
