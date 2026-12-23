"""Checks for the Stanley-19B explanation: hook characters split over vertices, n up to 5."""
import itertools, json, math, os, sys
import numpy as np
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from stanley_19 import Sym
Q=10**4                      # polynomials are evaluated at a large number and read off from the digits
def poly(x):
    o=[]
    while x:
        r=(x+Q//2)%Q-Q//2; o.append(int(r)); x=(x-r)//Q
    return o
def ev(p): return sum(int(c)*Q**k for k,c in enumerate(p))
def functionals(s):
    """val[a][v][x] = the functional for the hook (a,1,..) and vertex v at the basis element x."""
    n=s.n; val={1:[[(-1)**int(s.L[x]) for x in range(s.N)] for v in range(n)]}
    for k in range(1,n):
        B=list(itertools.permutations(range(1,n+1),k)); ix={b:i for i,b in enumerate(B)}; D=len(B); act=[]
        for i in range(1,n):
            j=[]; low=[]; nei=[]
            for b in B:
                w=list(b)+[y for y in range(1,n+1) if y not in b]; sb=tuple(i+1 if y==i else i if y==i+1 else y for y in b)
                nei.append(i not in b and i+1 not in b); low.append(w.index(i)<w.index(i+1)); j.append(ix[sb])
            act.append((j,low,nei))
        E=np.zeros((D,D),dtype=object); E[:]=0
        for i in range(D): E[i,i]=1
        M=[None]*s.N; M[0]=E
        for x in range(1,s.N):
            i=next(i for i in range(n-1) if s.L[s.Lf[i][x]]<s.L[x]); A=M[s.Lf[i][x]]; O=np.zeros((D,D),dtype=object); O[:]=0; j,low,nei=act[i]
            for r in range(D):          # T_s applied to the basis vector r, coefficients of the columns of A
                if nei[r]: O[r]-=A[r]
                elif low[r]: O[j[r]]-=A[r]
                else: O[r]+=(Q-1)*A[r]; O[j[r]]-=Q*A[r]
            M[x]=O
        val[k+1]=[[(-1)**k*sum(M[x][ix[b],ix[(v,)+b[:-1]]] for b in B if v not in b) for x in range(s.N)] for v in range(1,n+1)]
    return val
def hill(p,c2):
    """symmetric about c2/2 and rising to the middle"""
    g=lambda j: p[j] if 0<=j<len(p) else 0
    return all(g(j)==g(c2-j) for j in range(-2,max(len(p),c2)+3)) and all(g(j)<=g(j+1) for j in range(-1,10**3) if 2*j<c2)
def smooth(w): 
    n=len(w)
    for t in itertools.combinations(w,4):
        r=tuple(sorted(t).index(y)+1 for y in t)
        if r in ((3,4,1,2),(4,2,3,1)): return False
    return True
def graph(s,x):
    n=s.n; E=[]
    for j,k in itertools.combinations(range(1,n+1),2):
        t=list(range(1,n+1)); t[j-1],t[k-1]=k,j
        if s.C[x,s.ix[tuple(t)],0]: E.append((j,k))
    return E
def orient(n,E):
    for bits in itertools.product((0,1),repeat=len(E)):
        A=[(j,k) if b else (k,j) for (j,k),b in zip(E,bits)]; left=set(range(1,n+1)); go=True
        while go:
            go=False
            for v in list(left):
                if not any(a==v and b in left for a,b in A): left.discard(v); go=True
        if not left: yield [v for v in range(1,n+1) if all(a!=v for a,b in A)],[v for v in range(1,n+1) if all(b!=v for a,b in A)],sum(bits)
if __name__=='__main__':
    data={}
    for n in (2,3,4,5):
        s=Sym(n); c=s.coeffs(); V=functionals(s); PQ=[[ev(s.C[w,x]) for x in range(s.N)] for w in range(s.N)]; neg=0; nonsym=0; nz=0; sm=0; hooks=0; notuni=0
        for a in range(1,n+1):
            lam=s.lam.index((a,)+(1,)*(n-a))
            for w in range(s.N):
                p=[poly(sum(PQ[w][x]*V[a][v][x] for x in range(s.N) if PQ[w][x])) for v in range(n)]
                assert all(y>=0 for f in p for y in f),(n,a,w)
                tot=[sum(f[k] if k<len(f) else 0 for f in p) for k in range(12)]; assert tot==[int(y)*(n if a==1 else 1) for y in (list(s.c[w,lam])+[0]*12)[:12]],(n,a,w)
                assert hill(tot,int(s.L[w])); hooks+=1
                if a>1:
                    for f in p:
                        if f: nz+=1; nonsym+=any(f[j]!=(f[s.L[w]-j] if 0<=s.L[w]-j<len(f) else 0) for j in range(len(f)))
                    assert hill(p[0],int(s.L[w])-a+1) and hill(p[-1],int(s.L[w])+a-1)
                if a==n:
                    for v in range(n): assert p[v]==([0]*v+p[0] if p[0] else [])
                if n==4 and a>1: data.setdefault(''.join(map(str,s.P[w])),[]).append([' '.join(map(str,f)) for f in p])
                if smooth(s.P[w]):
                    E=graph(s,w); O=[(si[0],len(so),k) for si,so,k in orient(n,E) if len(si)==1]
                    con=all(any((j,k) in E for j in range(1,k)) for k in range(2,n+1)); assert len(E)==s.L[w]
                    if con:
                        for v in range(1,n+1):
                            f=[0]*12
                            for i,so,k in O:
                                if i==v: f[k]+=math.comb(so-1,n-a)
                            assert f==(p[v-1]+[0]*12)[:12]
                        if a==n:
                            r=[1]
                            for k in range(2,n+1): r=list(np.convolve(r,[1]*sum((j,k) in E for j in range(1,k))))
                            assert r==p[0]; sm+=1
        # expansion over the smaller algebra: all multiplicities are non-negative
        if n>2:
            t=Sym(n-1); cnt=0; delta=[s.ix[(v,)+tuple(y for y in range(1,n+1) if y!=v)] for v in range(1,n+1)]
            up=[{s.ix[tuple([c]+[z if z<c else z+1 for z in y])]:t.ix[y] for y in t.P} for c in range(1,n+1)]
            for u in range(s.N):
                h=[PQ[u][x] for x in range(s.N)]
                for v in range(1,n+1):
                    g=h[:]                       # multiply on the right by T of s_{v-1} ... s_1
                    for i in range(v-2,-1,-1):
                        o=[0]*s.N
                        for x in range(s.N):
                            if g[x]:
                                y=s.R[i][x]
                                if s.L[y]>s.L[x]: o[y]+=g[x]
                                else: o[y]+=Q*g[x]; o[x]+=(Q-1)*g[x]
                        g=o
                    for c in range(n):
                        z=[0]*t.N
                        for x,y in up[c].items(): z[y]=g[x]
                        for y in range(t.N-1,-1,-1):
                            m=z[y]
                            if m:
                                assert all(q>=0 for q in poly(m)); cnt+=1
                                for x in range(y+1): z[x]-=m*ev(t.C[y,x]) if t.C[y,x].any() else 0
            # one row: remove the last strand and complete every power to a symmetric string
            sub={s.ix[y+(n,)]:t.ix[y] for y in t.P}; L1=functionals(t)[n-1][0]; lam_t=[sum(ev(t.C[u,x])*L1[x] for x in range(t.N)) for u in range(t.N)]
            for w in range(s.N):
                if w in sub: continue
                z=[0]*t.N; tot=0
                for x,y in sub.items(): z[y]=PQ[w][x]
                for u in range(t.N-1,-1,-1):
                    m=z[u]
                    if m:
                        for x in range(u+1): z[x]-=m*ev(t.C[u,x])
                        for j,e in enumerate(poly(m)):
                            r=int(s.L[w]-t.L[u])-2*j
                            if e: assert e>0 and r>0; tot+=e*Q**j*sum(Q**i for i in range(r))*lam_t[u]
                assert tot==sum(PQ[w][x]*V[n][0][x] for x in range(s.N)),(n,w)
            print('  one-row reduction confirmed for all',s.N-t.N,'elements')
            print('  matrix entries: ',cnt,'multiplicities, none negative')
        print('n =',n,':',hooks,'hook values positive, symmetric, one hill; vertex values non-zero',nz,'not symmetric about the same middle',nonsym,'; connected smooth elements checked with orientations',sm)
    print(json.dumps(data,separators=(',',':')))
