"""Checks for the OPAC-030B page: fillings, the symmetric function facts, the two sign pairings and the swap maps."""
from itertools import permutations,product
from collections import Counter,defaultdict
from functools import lru_cache
def parts(n,m=None):
    m=m or n
    if n==0: yield ();return
    for a in range(min(n,m),0,-1):
        for r in parts(n-a,a): yield (a,)+r
conj=lambda mu:tuple(sum(p>i for p in mu) for i in range(mu[0]))
# cells in reading order, row 0 at the bottom
def cells(mu): return [(i,j) for i in range(len(mu)-1,-1,-1) for j in range(mu[i])]
def std(w,typ=0):
    n=len(w)
    def key(k):
        v=w[k];a=abs(v)
        if typ==1: r=(a,v<0)
        elif typ==2: r=(0,a) if v>0 else (1,-a)
        else: r=(a,0)
        return (r,k if v>0 else -k)
    o=sorted(range(n),key=key);s=[0]*n
    for i,k in enumerate(o): s[k]=i+1
    return s
def stats(mu,w,typ=0):
    C=cells(mu);T=dict(zip(C,std(w,typ)));cj=conj(mu);maj=inv=0
    for (i,j) in C:
        if i and T[i,j]>T[i-1,j]: maj+=1+cj[j]-1-i;inv-=mu[i]-1-j
    for a,u in enumerate(C):
        for v in C[a+1:]:
            if (u[0]==v[0] or (v[0]==u[0]-1 and v[1]<u[1])) and T[u]>T[v]: inv+=1
    return inv,maj
def words(c):
    base=[i+1 for i,m in enumerate(c) for _ in range(m)]
    return sorted(set(permutations(base)))
def dom(a,b):
    s=t=0
    for i in range(max(len(a),len(b))):
        s+=a[i] if i<len(a) else 0;t+=b[i] if i<len(b) else 0
        if s<t: return False
    return True
print('Example 2:',stats((3,3,2,1),[7,6,9,8,3,2,5,4,1]),'expected (5, 6)')
cnt=0
for n in range(1,6):
    for mu in parts(n):
        for lam in parts(n):
            A=Counter(stats(mu,w) for w in words(lam));B=Counter(stats(conj(mu),w)[::-1] for w in words(lam))
            assert A==B;cnt+=1
print('q,t-symmetry agrees for',cnt,'pairs shape, content up to 5 boxes')
def att(u,v): return (u[0]==v[0] and u[1]<v[1]) or (v[0]==u[0]-1 and v[1]<u[1])
def h1(mu,w):
    C=cells(mu)
    for a in range(1,len(w)+1):
        K=[k for k in range(len(w)) if abs(w[k])==a]
        P=[(v,u) for u in K for v in K if att(C[u],C[v])]
        if P:
            v=max(P)[0];u=max(x for y,x in P if y==v);r=list(w);r[u]=-r[u];return tuple(r)
    return tuple(w)
def h2(mu,w):
    C=cells(mu)
    for a in range(1,len(w)+1):
        K=[k for k in range(len(w)) if abs(w[k])==a and C[k][0]+1>a]
        if K: r=list(w);r[K[0]]=-r[K[0]];return tuple(r)
    return tuple(w)
def wt(mu,w,typ):
    q,t=stats(mu,w,typ);p=sum(v>0 for v in w);return (q+p,t) if typ==1 else (q,t+p)
def poly(L):
    c=Counter()
    for s,e in L: c[e]+=s
    return {k:v for k,v in c.items() if v}
def mul(p,q):
    r=defaultdict(int)
    for a,x in p.items():
        for b,y in q.items(): r[a[0]+b[0],a[1]+b[1]]+=x*y
    return {k:v for k,v in r.items() if v}
arm=lambda mu,c:mu[c[0]]-1-c[1];leg=lambda mu,c:conj(mu)[c[1]]-1-c[0]
num=0;ex=0
for n in range(1,5):
    for nu in parts(n):
        for lam in parts(n):
            for typ,h in ((1,h1),(2,h2)):
                fix=[]
                for w0 in words(lam):
                    for s in product((1,-1),repeat=n):
                        w=tuple(a*b for a,b in zip(w0,s));z=h(nu,w);num+=1
                        assert h(nu,z)==w
                        if z==w: fix.append(((-1)**sum(v<0 for v in w),wt(nu,w,typ),w))
                        else: assert wt(nu,z,typ)==wt(nu,w,typ)
                top=conj(nu) if typ==1 else nu
                if not dom(top,lam): assert not fix
                if lam==top:
                    e=[f for f in fix if f[1][0]==min(x[1][0] for x in fix)and f[1][1]==max(x[1][1] for x in fix)]
                    assert len(e)==1;s,(a,b),w=e[0]
                    assert all(x[1][0]>=a and x[1][1]<=b for x in fix) and sum(x[1]==(a,b) for x in fix)==1
                    want=(((-1)**n,(0,sum(i*p for i,p in enumerate(nu)))) if typ==1 else (1,(0,sum((i+1)*p for i,p in enumerate(nu)))))
                    assert (s,(a,b))==want;ex+=1
                    P={(0,0):1}
                    for c in cells(nu): P=mul(P,{(arm(nu,c)+1,0):1,(0,leg(nu,c)):-1} if typ==1 else {(0,leg(nu,c)+1):1,(arm(nu,c),0):-1})
                    assert P==poly((s,e) for s,e,_ in fix)
print('both sign pairings checked on',num,'signed fillings;',ex,'exposed units and product formulas agree')
# swap maps of Section 6 of the paper (letters 0 and 1 stand for a and a+1)
def inv_I(D,I,T): return sum(T[c]==1 and T[d]==0 for c,d in I if c in T and d in T)
@lru_cache(None)
def E(D,I,W):
    T=dict(zip(D,W));m=len(D)
    if m==0 or 2*sum(W)==m: return W
    cm=D[-1];js=[j for j in range(m-1) if (D[j],cm) in I]
    if not js: return E(D[:-1],I,W[:-1])+(1-W[-1],)
    j=js[0];D2=D[:j]+D[j+1:-1];I1=I-{(D[j],cm)}
    def inner(W):
        r=E(D2,I,W[:j]+W[j+1:-1]);return r[:j]+(W[j],)+r[j:]+(W[-1],)
    if W[j]==1 and W[-1]==0: return inner(W)
    W=E(D,I1,W)
    while W[j]==1 and W[-1]==0: W=E(D,I1,inner(W))
    return W
def Fm(D,I,W):
    m=len(D)
    if 2*sum(W)==m: return W
    H=[k for k,c in enumerate(D) if (c[0]-1,c[1]) in D];low={k:D.index((D[k][0]-1,D[k][1])) for k in H}
    S=set();W=E(D,I,W);steps=0
    des=lambda W:[k for k in H if W[k]==1 and W[low[k]]==0]
    while des(W):
        S^={des(W)[0]};out={x for k in S for x in (k,low[k])};keep=[k for k in range(m) if k not in out]
        r=E(tuple(D[k] for k in keep),I,tuple(W[k] for k in keep));W=list(W)
        for k,v in zip(keep,r): W[k]=v
        W=tuple(W);steps+=1
    assert not S
    return W
tot=0
for n in range(1,7):
    for nu in parts(n):
        C=cells(nu);I=frozenset((u,v) for a,u in enumerate(C) for v in C[a+1:] if att(u,v))
        for mask in range(1,1<<n):
            D=tuple(c for k,c in enumerate(C) if mask>>k&1)
            for W in product((0,1),repeat=len(D)):
                Z=E(D,I,W);assert E(D,I,Z)==W and sum(Z)==len(D)-sum(W) and inv_I(D,I,dict(zip(D,Z)))==inv_I(D,I,dict(zip(D,W)))
                T=dict(zip(D,W))
                if any((c[0]-1,c[1]) in T and T[c]==1 and T[c[0]-1,c[1]]==0 for c in D): continue
                Z=Fm(D,I,W);U=dict(zip(D,Z));assert Fm(D,I,Z)==W and sum(Z)==len(D)-sum(W) and inv_I(D,I,U)==inv_I(D,I,T)
                assert not any((c[0]-1,c[1]) in U and U[c]==1 and U[c[0]-1,c[1]]==0 for c in D);tot+=1
print('swap maps checked on',tot,'descent-free two-letter fillings')
# the full swap of two contents
def swap(nu,w,a):
    C=cells(nu);T=dict(zip(C,w));D0={c for c in C if T[c] in (a,a+1)}
    for c in list(D0):
        b=(c[0]-1,c[1])
        if T[c]==a+1 and T.get(b)==a: D0-={c,b}
    D=tuple(c for c in C if c in D0);I=frozenset((u,v) for x,u in enumerate(C) for v in C[x+1:] if att(u,v))
    for c,v in zip(D,Fm(D,I,tuple(T[c]-a for c in D))): T[c]=a+v
    return tuple(T[c] for c in C)
k=0
for n in range(1,6):
    for nu in parts(n):
        for w in product(range(1,4),repeat=n):
            for a in (1,2):
                z=swap(nu,w,a);assert stats(nu,z)==stats(nu,w) and swap(nu,z,a)==w;k+=1
                assert z.count(a)==w.count(a+1) and z.count(a+1)==w.count(a)
print('content swap checked on',k,'fillings')
# Example 28: the determinant of A_(2,1,1) has leading term t^9 - q t^9, with cancelling objects at t^10
def P(z):  # objects of the brick matrix for n = 4, as lists of (sign, weight)
    Pn=list(parts(4));M={}
    for lam in Pn:
        for nu in Pn:
            L=[]
            for order in set(permutations(range(len(nu)))):
                b=[nu[i] for i in order];rows=[];k=0;good=True
                for r in lam:
                    row=[];s=0
                    while s<r and k<len(b): row.append(k);s+=b[k];k+=1
                    good&=s==r;rows.append(row)
                if good and k==len(b): L.append(tuple(tuple(b[i] for i in row) for row in rows))
            obj=[]
            for f in set(L):
                for sg in product((1,-1),repeat=len(f)):
                    s=1;p=0
                    for row,g in zip(f,sg):
                        s*=(-1)**(len(row)-1)*g
                        if g>0: p+=row[0]
                    obj.append((s,(p,0) if z=='q' else (0,p)))
            M[lam,nu]=obj
    return Pn,M
Pn,Mt=P('t');_,Mq=P('q');mu=(2,1,1)
A=[[Mt[l,n] if l>mu else ([(1,(0,0))] if n==(4,) else []) if l==mu else Mq[conj(l),n] for n in Pn] for l in Pn]
obj=Counter()
for s in permutations(range(5)):
    sg=(-1)**sum(s[i]>s[j] for i in range(5) for j in range(i+1,5))
    for ch in product(*(A[i][s[i]] for i in range(5))):
        x=sg;q=t=0
        for a,(b,c) in ch: x*=a;q+=b;t+=c
        obj[(q,t),x]+=1
gf={k:obj[k,1]-obj[k,-1] for k,_ in obj};gf={k:v for k,v in gf.items() if v}
top=max(t for q,t in gf);print('Example 28: leading terms',{k:v for k,v in gf.items() if k[1]==top},'objects of pure t^10:',obj[(0,10),1],'plus',obj[(0,10),-1],'minus')
