"""Checks for the Stanley-01 page: face counts, Lefschetz ranks, rigidity, biased pairings, bounds."""
import itertools as it,random
from math import comb
P=1000003
random.seed(1)
rnd=lambda:random.randrange(1,P)
def rref(M,n):
    M=[r[:] for r in M];piv=[];r=0
    for c in range(n):
        k=next((i for i in range(r,len(M)) if M[i][c]%P),None)
        if k is None: continue
        M[r],M[k]=M[k],M[r];q=pow(M[r][c],-1,P);M[r]=[x*q%P for x in M[r]]
        for i in range(len(M)):
            if i!=r and M[i][c]:
                f=M[i][c];M[i]=[(x-f*y)%P for x,y in zip(M[i],M[r])]
        piv.append(c);r+=1
        if r==len(M): break
    return M[:r],piv
rank=lambda M:len(rref(M,len(M[0]))[1]) if M and M[0] else 0
def closure(F):
    S=set()
    for f in F:
        for k in range(len(f)+1): S|={tuple(sorted(c)) for c in it.combinations(f,k)}
    return S
def fvec(F,d): S=closure(F);return [sum(len(s)==i for s in S) for i in range(d+1)]
def hvec(F,d): f=fvec(F,d);return [sum((-1)**(k-i)*comb(d-i,k-i)*f[i] for i in range(k+1)) for k in range(d+1)]
def macaulay(a,i):
    s=0
    while a and i:
        n=i
        while comb(n+1,i)<=a: n+=1
        s+=comb(n+1,i+1);a-=comb(n,i);i-=1
    return s
def isM(g): return g[0]==1 and all(x>=0 for x in g) and all(g[i+1]<=macaulay(g[i],i) for i in range(1,len(g)-1))
class Ring:
    """A(D)=face ring modulo linear forms; X[v] is the coordinate vector of v (any length)."""
    def __init__(s,F,X):
        s.S=closure(F);s.V=sorted(v for (v,) in [x for x in s.S if len(x)==1]);s.X=X;s.d=len(next(iter(X.values())));s.c={}
    def mon(s,k): return [m for m in it.combinations_with_replacement(s.V,k) if tuple(sorted(set(m))) in s.S]
    def deg(s,k):
        """returns monomials, index, reduced relations, pivot->row, free columns"""
        if k in s.c: return s.c[k]
        M=s.mon(k);I={m:i for i,m in enumerate(M)};R=[]
        if k:
            for m in s.mon(k-1):
                for t in range(s.d):
                    r=[0]*len(M)
                    for v in s.V:
                        q=tuple(sorted(m+(v,)))
                        if q in I: r[I[q]]=(r[I[q]]+s.X[v][t])%P
                    R.append(r)
        R,p=rref(R,len(M)) if R else ([],[])
        s.c[k]=(M,I,dict(zip(p,R)),[c for c in range(len(M)) if c not in set(p)]);return s.c[k]
    def dim(s,k): return len(s.deg(k)[3])
    def nf(s,k,vec):
        M,I,R,fr=s.deg(k);v=[0]*len(M)
        for m,c in vec.items():
            if m in I: v[I[m]]=(v[I[m]]+c)%P
        out=[v[c] for c in fr]
        for p,r in R.items():
            if v[p]:
                for j,c in enumerate(fr): out[j]=(out[j]-v[p]*r[c])%P
        return out
    def mul(s,k,l,pw):
        """matrix of l^pw : A^k -> A^(k+pw), l a dict v->coefficient"""
        M,I,R,fr=s.deg(k);rows=[]
        for c in fr:
            vec={M[c]:1}
            for _ in range(pw):
                n={}
                for m,a in vec.items():
                    for v,b in l.items():
                        q=tuple(sorted(m+(v,)))
                        if tuple(sorted(set(q))) in s.S: n[q]=(n.get(q,0)+a*b)%P
                vec=n
            rows.append(s.nf(k+pw,vec))
        return rows
gen=lambda V,d:{v:[rnd() for _ in range(d)] for v in V}
verts=lambda F:sorted({v for f in F for v in f})
def lef(F,d,X=None):
    A=Ring(F,X or gen(verts(F),d));l={v:rnd() for v in A.V}
    return [A.dim(k) for k in range(d+1)],[rank(A.mul(k,l,d-2*k)) if 2*k<d else A.dim(k) for k in range(d//2+1)]
simplex=lambda d:[tuple(c) for c in it.combinations(range(d+1),d)]
cross=lambda d:[tuple(2*i+b for i,b in enumerate(c)) for c in it.product((0,1),repeat=d)]
def flips(F,d,steps,maxn):
    """random bistellar flips: stays a PL sphere"""
    F={tuple(sorted(f)) for f in F};new=max(verts(F))+1
    for _ in range(steps):
        S=closure(F);i=random.randrange(d)
        if i==0:
            if len(verts(F))>=maxn: continue
            f=random.choice(sorted(F));F.remove(f);F|={tuple(sorted(set(f)-{x}|{new})) for x in f};new+=1;continue
        A=random.choice(sorted(s for s in S if len(s)==d-i))
        L=[tuple(sorted(set(f)-set(A))) for f in F if set(A)<=set(f)];B=verts(L)
        if len(B)!=i+1 or len(L)!=i+1 or tuple(B) in S: continue
        F={f for f in F if not set(A)<=set(f)}|{tuple(sorted(set(B)|set(A)-{a})) for a in A}
    m={v:i for i,v in enumerate(verts(F))};return [tuple(m[v] for v in f) for f in F]
if __name__=='__main__':
    print('1. h, g and Lefschetz ranks for generic coordinates')
    T=0;seen=set()
    for d,num,mx in ((3,12,9),(4,14,9),(5,8,8)):
        for j in range(num):
            F=cross(d) if j==0 and d<5 else flips(simplex(d),d,random.randrange(10,60),mx)
            h=hvec(F,d);D,r=lef(F,d);g=[h[0]]+[h[i]-h[i-1] for i in range(1,d//2+1)]
            assert D==h==h[::-1] and r==h[:d//2+1] and isM(g),(F,h,D,r)
            T+=1;seen.add((d,tuple(h)))
    print('  ',T,'spheres: dimensions equal h, every Lefschetz map is an isomorphism;',len(seen),'different h-lists')
    print('   examples',sorted(seen)[:4],sorted(seen)[-3:])
    print('   Macaulay: next size after 3 in degree 1:',macaulay(3,1),'; after 4 in degree 2:',macaulay(4,2))
    print('2. Laman and rigidity')
    def rig(E,n,dim):
        X=[[rnd() for _ in range(dim)] for _ in range(n)];M=[]
        for a,b in E:
            r=[0]*(dim*n)
            for t in range(dim): r[a*dim+t]=(X[a][t]-X[b][t])%P;r[b*dim+t]=-r[a*dim+t]%P
            M.append(r)
        return rank(M)
    for n in (3,4,5,6):
        pairs=list(it.combinations(range(n),2));c=l=0
        for E in it.combinations(pairs,2*n-3):
            c+=1;ok=all(sum(a in W and b in W for a,b in E)<=2*len(W)-3 for k in range(2,n+1) for W in map(set,it.combinations(range(n),k)))
            l+=ok;assert ok==(rig(E,n,2)==2*n-3)
        print('   n =',n,':',c,'frames with',2*n-3,'bars,',l,'pass the count, and exactly these are stiff')
    k=0
    for _ in range(40):
        F=flips(simplex(3),3,60,14);E=[s for s in closure(F) if len(s)==2];n=len(verts(F));assert rig(E,n,3)==len(E)==3*n-6;k+=1
    print('  ',k,'random triangulated spheres: 3n-6 bars, all stiff in space')
    print('3. subcomplexes: kappa and the bound f_k <= (k+2) f_(k-1)')
    c=0;best={1:0,2:0}
    for k,d,num in ((1,3,150),(2,5,60)):
        for _ in range(num):
            S=flips(simplex(d),d,50,10 if d==3 else 8);X=gen(verts(S),d);A=Ring(S,X)
            fs=[s for s in closure(S) if len(s)==k+1];D=random.sample(sorted(fs),random.randrange(1,len(fs)+1));B=Ring(D,X)
            ka=[A.dim(j)-B.dim(j) for j in (k,k+1)];f=fvec(D,k+1);assert ka[0]<=ka[1] and f[k+1]<=(k+2)*f[k]
            best[k]=max(best[k],f[k+1]/f[k]);c+=1
    print('  ',c,'subcomplexes, largest ratios seen',{k:round(v,3) for k,v in best.items()})
    print('4. a bad choice of coordinates')
    S=[]
    for i in range(4):
        t=[j for j in range(4) if j!=i]
        for x in t: S.append(tuple(sorted(set(t)-{x}|{4+i})))
    X={v:[rnd(),rnd(),0 if v<4 else rnd()] for v in range(8)};A=Ring(S,X);G=Ring(list(it.combinations(range(4),2)),{v:X[v] for v in range(4)})
    print('   dims',[A.dim(k) for k in range(4)],'kappa',A.dim(1)-G.dim(1),A.dim(2)-G.dim(2),'rank of l:',rank(A.mul(1,{v:rnd() for v in A.V},1)),'; generic coordinates give',lef(S,3)[1])
    print('5. biased pairing on the ideal of a subcomplex')
    def biased(S,X,D,k):
        """is every nonzero element of K^k(S,D) seen by K^(d-k)?  returns (dim K^k, rank)"""
        A=Ring(S,X);d=A.d;C=closure(D) if D else {()}
        ide=lambda j:[m for m in A.mon(j) if tuple(sorted(set(m))) not in C]
        a,b=ide(k),ide(d-k)
        ka=rank([A.nf(k,{m:1}) for m in a]) if a else 0
        G=[[A.nf(d,{tuple(sorted(x+y)):1})[0] for y in b] for x in a]
        return ka,rank(G) if a and b else 0
    c=0
    for k,num,mx in ((1,40,8),(2,14,7)):
        d=2*k
        for _ in range(num):
            S=flips([(i,(i+1)%5) for i in range(5)] if d==2 else simplex(4),d,30,mx);X=gen(verts(S),d)
            allf=[s for s in closure(S) if 0<len(s)<=d-1];D=random.sample(sorted(allf),random.randrange(1,min(9,len(allf)))) 
            p,q=biased(S,X,D,k);assert p==q,(S,D,p,q);c+=1
    print('  ',c,'pairs (sphere, subcomplex): never a hidden element for random coordinates')
    sq=[(0,1),(1,2),(2,3),(0,3)]
    print('   square with opposite corners on one line:',biased(sq,{0:[1,0],1:[0,1],2:[-1,0],3:[0,-1]},[(0,),(2,)],1),'moved a little:',biased(sq,{0:[1,0],1:[0,1],2:[-1,7],3:[0,-1]},[(0,),(2,)],1))
    # suspension: sphere E of dimension 2k-2 inside susp E
    c=0
    for _ in range(12):
        E=flips(simplex(3),3,25,7);n=len(verts(E));S=[f+(p,) for f in E for p in (n,n+1)];X=gen(range(n),4);X[n]=[0,0,0,1];X[n+1]=[0,0,0,P-1]
        if _%3==0:
            for v in range(4): X[v][3]=(3*X[v][0]+5*X[v][1])%P
        p,q=biased(S,X,E,2);A=Ring(E,{v:X[v][:3] for v in range(n)});r=rank(A.mul(1,{v:X[v][3] for v in range(n)},1));e=Ring(E,{v:X[v] for v in range(n)}).dim(2)
        assert (p==q)==(r==A.dim(1))==(e==0);c+=1
    E=[tuple(sorted(f)) for f in S and []]
    print('  ',c,'suspended 2-spheres: pairing works <=> height is a Lefschetz element <=> no 2-stress')
    X={v:[rnd(),rnd(),0 if v<4 else rnd()] for v in range(8)};S8=[]
    for i in range(4):
        t=[j for j in range(4) if j!=i]
        for x in t: S8.append(tuple(sorted(set(t)-{x}|{4+i})))
    X4={v:X[v]+[rnd()] for v in X};X4[8]=[0,0,0,1];X4[9]=[0,0,0,P-1];SS=[f+(p,) for f in S8 for p in (8,9)];p,q=biased(SS,X4,S8,2);print('   suspension of the bad example:',(p,q))
    print('6. perturbation lemma')
    for _ in range(300):
        m,n=random.randrange(2,7),random.randrange(2,7);r=random.randrange(1,min(m,n)+1)
        U=[[rnd() for _ in range(r)] for _ in range(m)];W=[[rnd() for _ in range(n)] for _ in range(r)]
        a=[[sum(U[i][t]*W[t][j] for t in range(r))%P for j in range(n)] for i in range(m)]
        s=random.randrange(1,4);b=[[0]*n for _ in range(m)]
        for _ in range(s):
            u=[rnd() for _ in range(m)];w=[rnd() for _ in range(n)];b=[[(b[i][j]+u[i]*w[j])%P for j in range(n)] for i in range(m)]
        # rows are vectors of X, maps act on rows
        both=rank([x+y for x,y in zip(a,b)]);ka=m-rank(a)
        # kernel of a
        R,p=rref([a[i]+[int(i==j) for j in range(m)] for i in range(m)],n);
        full,_p=rref([a[i]+[int(i==j) for j in range(m)] for i in range(m)],n+m);ker=[row[n:] for row,q in zip(full,_p) if q>=n]
        bk=[[sum(v[i]*b[i][j] for i in range(m))%P for j in range(n)] for v in ker]
        trans=(rank(a+bk)==rank(a)+(rank(bk) if bk else 0))
        e=rnd();s_=rank([[(x+e*y)%P for x,y in zip(p_,q_)] for p_,q_ in zip(a,b)])
        if trans: assert s_==both
    print('   300 random pairs: when the condition holds, the kernel of the mix is the common kernel')
    print('7. Kuehnel count')
    for k in (1,2,3):
        for n in range(2*k+3,2*k+9): assert comb(n-k-1,k+1)-comb(n-k-2,k)==comb(n-k-2,k+1)
    F7=[tuple(sorted(((i)%7,(i+1)%7,(i+3)%7))) for i in range(7)]+[tuple(sorted(((i)%7,(i+2)%7,(i+3)%7))) for i in range(7)]
    print('   7-point torus f =',fvec(F7,3),': n-k-2 gives',comb(4,2),'<=',3*2,'; n-k-1 would give',comb(5,2),'> 6')
    n=7;X=gen(range(7),3);A=Ring(F7,X);print('   its ring dimensions',[A.dim(k) for k in range(4)],'h =',hvec(F7,3))
