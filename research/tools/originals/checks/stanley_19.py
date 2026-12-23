"""Checks for the Stanley-19 explanation: monomial characters on the Kazhdan-Lusztig basis, small sizes."""
import itertools, math, random, sys
from functools import lru_cache
from fractions import Fraction as F
import numpy as np
def parts(n,m=None):
    m=n if m is None else m
    if n==0: yield (); return
    for k in range(min(n,m),0,-1):
        for r in parts(n-k,k): yield (k,)+r
@lru_cache(None)
def K(l,m):
    """Number of semistandard fillings of shape l and content m."""
    if not m: return int(not l)
    k=m[-1]; l=l+(0,); tot=0
    def rec(i,rem,out):
        nonlocal tot
        if i==len(l)-1:
            if rem==0: tot+=K(tuple(x for x in out if x),m[:-1])
            return
        for d in range(min(rem,l[i]-l[i+1])+1): rec(i+1,rem-d,out+(l[i]-d,))
    rec(0,k,()); return tot
class Sym:
    def __init__(s,n,D=None):
        s.n=n; s.P=sorted(itertools.permutations(range(1,n+1)),key=lambda w:(s.l(w),w)); s.ix={w:i for i,w in enumerate(s.P)}; s.L=np.array([s.l(w) for w in s.P]); s.N=len(s.P)
        s.R=np.array([[s.ix[w[:i]+(w[i+1],w[i])+w[i+2:]] for w in s.P] for i in range(n-1)]).reshape(n-1,s.N)
        inv=np.array([s.ix[tuple(w.index(k)+1 for k in range(1,n+1))] for w in s.P]); s.inv=inv; s.Lf=np.array([inv[s.R[i][inv]] for i in range(n-1)]).reshape(n-1,s.N); s.D=max(s.L)+2; s.kl()
    @staticmethod
    def l(w): return sum(a>b for a,b in itertools.combinations(w,2))
    def kl(s):
        C=np.zeros((s.N,s.N,s.D),int); C[0,0,0]=1   # C[w,v] = polynomial P_{v,w}
        for w in range(1,s.N):
            i=next(i for i in range(s.n-1) if s.L[s.R[i][w]]<s.L[w]); y=s.R[i][w]; r=s.R[i]; h=np.zeros((s.N,s.D),int); up=s.L[r]>s.L
            a=C[y]; h+=np.where(up[:,None],a+a[r],0)*1
            # (T_v + T_vs)(coefficients): C_y(T_s+1): T_v(T_s+1)=T_vs+T_v (up); q T_vs + q T_v (down)
            h=np.zeros((s.N,s.D),int); aq=np.zeros_like(a); aq[:,1:]=a[:,:-1]
            U=np.where(up)[0]; h[U]+=a[U]; h[r[U]]+=a[U]; V=np.where(~up)[0]; h[V]+=aq[V]; h[r[V]]+=aq[V]
            for z in range(w-1,-1,-1):
                d=s.L[w]-s.L[z]
                if d>0 and d%2==0 and h[z,d//2]:
                    m=h[z,d//2]; k=d//2; h[:,k:]-=m*C[z][:,:s.D-k]
            C[w]=h
        s.C=C
    def traces(s):
        """Coefficient of h_lambda in the characteristic of T_v, for each v (a polynomial in q)."""
        n=s.n; lam=list(parts(n)); s.lam=lam; Kinv=np.linalg.inv(np.array([[K(a,b) for b in lam] for a in lam],float)).round().astype(int)
        def mulh(f,g,D):
            o={}
            for a,x in f.items():
                for b,y in g.items():
                    k=tuple(sorted(a+b,reverse=True)); o[k]=o.get(k,np.zeros(D,int))+np.convolve(x,y)[:D]
            return o
        def hook(k):
            ps=list(parts(k)); M=np.linalg.inv(np.array([[K(a,b) for b in ps] for a in ps],float)).round().astype(int); o={p:np.zeros(s.D,int) for p in ps}
            for j in range(k):
                a=ps.index((k-j,)+(1,)*j)
                for b,p in enumerate(ps): o[p][k-1-j]+=(-1)**j*M[b][a]   # s_a = sum_b (K^-1)_{b a} h_b
            return o
        T=np.zeros((s.N,len(lam),s.D),int); done=np.zeros(s.N,bool)
        for v in range(s.N):
            if done[v]: continue
            # explore the cyclic shift class
            cls=[v]; seen={v}; red=None
            for u in cls:
                for i in range(s.n-1):
                    t=s.Lf[i][s.R[i][u]]
                    if s.L[t]==s.L[u] and t not in seen: seen.add(t); cls.append(t)
                    if s.L[t]==s.L[u]-2: red=(u,i,t)
            if red:
                u,i,t=red; a=s.Lf[i][u]; X=T[a]; Y=T[t]; val=-X.copy(); val[:,1:]+=X[:,:-1]+Y[:,:-1]
            else:
                w=s.P[v]; cyc=[]; left=set(range(1,n+1))
                while left:
                    x=y=min(left); c=0
                    while y in left: left.remove(y); y=w[y-1]; c+=1
                    cyc.append(c)
                f={():np.eye(1,s.D,0,dtype=int)[0]}
                for c in cyc: f=mulh(f,hook(c),s.D)
                val=np.array([f.get(p,np.zeros(s.D,int)) for p in lam])
            for u in seen: T[u]=val; done[u]=True
        s.T=T; return T
    def coeffs(s):
        T=s.traces(); D=s.D; o=np.zeros((s.N,len(s.lam),2*D),int)
        for k in range(D):
            A=s.C[:,:,k]
            if A.any(): o[:,:,k:k+D]+=np.tensordot(A,T,axes=(1,0))
        s.c=o; return o
def order(n):
    P=list(parts(n)); f={a:K(a,(1,)*n) for a in P}; ge=[[all(K(a,m)*f[b]>=K(b,m)*f[a] for m in P) for b in P] for a in P]; dom=[[K(a,b)>0 for b in P] for a in P]; N=len(P)
    def lattice():
        for i in range(N):
            for j in range(i):
                for lo in (1,0):
                    B=[k for k in range(N) if (ge[i][k] and ge[j][k] if lo else ge[k][i] and ge[k][j])]
                    if sum(all((ge[k][b] if lo else ge[b][k]) for b in B) for k in B)!=1: return False
        return True
    c=lambda M: sum(M[i][j] for i in range(N) for j in range(N) if i!=j)
    return P,f,ge,dom,c(ge),c(dom),lattice()
if __name__=='__main__':
    for n in range(2,7):
        s=Sym(n); c=s.coeffs(); bad=0
        assert (c>=0).all()
        for w in range(s.N):
            for p in range(len(s.lam)):
                v=c[w,p,:s.L[w]+1]; assert (c[w,p,s.L[w]+1:]==0).all() and (v==v[::-1]).all() and all(v[i]<=v[i+1] for i in range(len(v)//2) if i+1<=s.L[w]//2)
        # descent-maximal pairs
        ext=0; le=s.C[:,:,0]>0
        for w in range(s.N):
            ok=le[w].copy()
            for i in range(n-1):
                if s.L[s.R[i][w]]<s.L[w]: ok&=s.L[s.R[i]]<s.L
                if s.L[s.Lf[i][w]]<s.L[w]: ok&=s.L[s.Lf[i]]<s.L
            ext+=ok.sum()
        print(n,'all',s.N*len(s.lam),'polynomials non-negative, symmetric, unimodal; Bruhat pairs',int(le.sum()),'extremal',int(ext),'largest value',int(c.sum(2).max()),'zero values',int((c.sum(2)==0).sum()))
        if n in (3,4): globals()['S%d'%n]=s
    for w in ((3,4,1,2),(4,2,3,1)): print(w,[(p,[int(x) for x in S4.c[S4.ix[w],k][:7]]) for k,p in enumerate(S4.lam)])
    print('S3',{s:[[int(x) for x in S3.c[S3.ix[s],k][:4]] for k in range(3)] for s in S3.P}); print('phi_q',{s:[[int(x) for x in S3.T[S3.ix[s],k][:4]] for k in range(3)] for s in S3.P})
    # independent: traces on induced modules for q=2,3
    for n in (3,4,5):
        s=Sym(n); s.traces(); 
        for q in (2,3):
            for mu in parts(n):
                words=sorted(set(itertools.permutations([i for i,k in enumerate(mu) for _ in range(k)]))); ix={w:i for i,w in enumerate(words)}; G=[]
                for i in range(n-1):
                    M=np.zeros((len(words),)*2,dtype=object); M[:]=0
                    for w in words:
                        t=w[:i]+(w[i+1],w[i])+w[i+2:]; a=ix[w]
                        if w[i]==w[i+1]: M[a,a]=q
                        elif w[i]<w[i+1]: M[ix[t],a]=1
                        else: M[ix[t],a]=q; M[a,a]=q-1
                    G.append(M)
                Mats={0:np.array(np.eye(len(words),dtype=int),dtype=object)}
                for v in range(1,s.N):
                    i=next(i for i in range(n-1) if s.L[s.R[i][v]]<s.L[v]); Mats[v]=Mats[s.R[i][v]].dot(G[i])
                    e=sum(int(np.trace(np.array([[0]])) or 0) for _ in ())
                    tr=sum(Mats[v][k,k] for k in range(len(words)))
                    N=[sum(K(a,mu)*K(a,l) for a in s.lam) for l in s.lam]   # h_mu = sum N m_l
                    assert tr==sum(N[k]*sum(int(x)*q**j for j,x in enumerate(s.T[v,k])) for k in range(len(s.lam))),(n,q,mu,v)
    print('traces agree with induced modules for n=3,4,5 at q=2,3')
    for n in range(3,11):
        P,f,ge,dom,a,b,lat=order(n); print(n,len(P),'comparable',a,'dominance',b,'lattice',lat)
        best=0
        if n<=8:
            Q=[p for p in P if p not in ((n,),(1,)*n)]; M=[m for m in P if m!=(1,)*n]; V={p:[F(K(p,m),f[p]) for m in M] for p in Q}
            def rec(i,cur,k):
                global best; best=max(best,k)
                for j in range(i,len(Q)):
                    t=[x+y for x,y in zip(cur,V[Q[j]])]
                    if max(t)<=1: rec(j+1,t,k+1)
            rec(0,[0]*len(M),0); print('   largest sum below the permanent:',best)
    P=list(parts(6)); f={a:K(a,(1,)*6) for a in P}; print('example',[(m,10*((K((6,),m)+2*K((1,)*6,m))-sum(F(K(a,m),f[a]) for a in ((3,1,1,1),(2,2,2),(2,1,1,1,1))))) for m in P])
    # block matrices and random matrices, n=4
    s=S4; pc=s.C.sum(2); n=4; w0=s.N-1; rev=np.array([s.ix[tuple(5-x for x in w)] for w in s.P])
    I=np.array([[(-1)**(int(s.L[v]-s.L[w]))*int(pc[rev[w],rev[v]]) for v in range(s.N)] for w in range(s.N)])
    c=s.c.sum(2); phi=s.T.sum(2); assert (I.T@c==phi).all()
    def chart(rng):
        A=np.eye(4)
        for lo in (1,0):
            for i in (0,1,0,2,1,0):
                E=np.eye(4); t=math.exp(rng.uniform(-4,4)); E[(i+1,i) if lo else (i,i+1)]=t; A=A@E
        return A
    rng=random.Random(1); mn=9; neg=0
    for _ in range(20000):
        A=chart(rng); mon=np.array([math.prod(A[i,w[i]-1] for i in range(4)) for w in s.P]); im=I@mon; im/=im.sum(); assert im.min()>-1e-9
        g=.5*(im[s.ix[1,4,3,2]]+im[s.ix[3,2,1,4]])-im[s.ix[3,4,1,2]]; mn=min(mn,g)
    print('special element, smallest value in 20000 random matrices',mn)
    # chains, conjugation, and the value of the sum example at a cycle of length 6
    conj=lambda a: tuple(sum(x>i for x in a) for i in range(a[0]))
    two=[]
    for n in range(2,11):
        P,f,ge,dom,a,b,lat=order(n); ix={p:i for i,p in enumerate(P)}; ch=lambda L: all(ge[ix[x]][ix[y]] for x,y in zip(L,L[1:]))
        assert ch([(n-k,)+(1,)*k for k in range(n)]) and ch([(2,)*k+(1,)*(n-2*k) for k in range(n//2,-1,-1)])
        if ch([tuple(x for x in (n-k,k) if x) for k in range(n//2+1)]): two.append(n)
        anti=all(ge[ix[x]][ix[y]]==ge[ix[conj(y)]][ix[conj(x)]] for x in P for y in P); assert anti==(n<4)
        for l in P:
            if l[0]<2: continue
            c=conj(l); k=c[-1]; m=conj(c[:-1])+(1,)*k; assert ge[ix[l]][ix[m]],(l,m)
    print('two-row chains hold for',two)
    # exponents for n=3: the expansion of the six immanants in a chart with six parameters
    def pm(a,b):
        o={}
        for x,c in a.items():
            for y,d in b.items():
                k=tuple(i+j for i,j in zip(x,y)); o[k]=o.get(k,0)+c*d
        return o
    def pa(a,b,c=1):
        o=dict(a)
        for k,v in b.items(): o[k]=o.get(k,0)+c*v
        return {k:v for k,v in o.items() if v}
    one={(0,)*6:1}; M=[[one if i==j else {} for j in range(3)] for i in range(3)]
    for k,(i,j) in enumerate(((1,0),(2,1),(1,0),(0,1),(1,2),(0,1))):
        t={tuple(int(a==k) for a in range(6)):1}
        for r in range(3): M[r][j]=pa(M[r][j],pm(M[r][i],t))
    s=S3; pc=s.C.sum(2); rv=[s.ix[tuple(4-x for x in w)] for w in s.P]; ex={}
    for w in range(6):
        f={}
        for v in range(6):
            c=(-1)**int(s.L[v]-s.L[w])*int(pc[rv[w],rv[v]])
            if c: f=pa(f,pm(pm(M[0][s.P[v][0]-1],M[1][s.P[v][1]-1]),M[2][s.P[v][2]-1]),c)
        assert min(f.values())>0
        for k in f: ex.setdefault(k,{})[s.P[w]]=f[k]
    print('exponents for n=3:',len(ex))
    for w,a,c in (((1,2,3),(0,)*6,(-1,)*6),((1,3,2),(0,1,0,0,1,0),(-1,1,-1,-1,1,-1)),((2,1,3),(0,0,1,0,0,1),(-1,-1,1,-1,-1,1)),((2,3,1),(0,1,1,0,1,1),(-1,1,0,-1,1,1)),((3,1,2),(1,1,0,1,1,0),(1,1,-1,0,1,-1)),((3,2,1),(0,1,2,1,1,1),(-1,1,1,0,1,1))):
        d=lambda x: sum(p*q for p,q in zip(x,c)); assert set(ex[a])=={w} and all(d(a)>d(b) for b in ex if b!=a)
    print('certificates for n=3 confirmed')
    import json; s=S4; print(json.dumps({''.join(map(str,w)):[' '.join(str(int(x)) for x in s.c[s.ix[w],k][:s.L[s.ix[w]]+1]) if s.c[s.ix[w],k].any() else '' for k in range(5)] for w in s.P},separators=(',',':')))
