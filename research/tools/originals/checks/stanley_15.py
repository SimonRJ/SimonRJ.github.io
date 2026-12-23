"""Checks for the Stanley-15 explanation: Kazhdan-Lusztig bases and the signs of Lefschetz forms."""
import itertools, math, sys
from collections import defaultdict
from functools import lru_cache
import numpy as np
class Cox:
    """Coxeter group in its reflection representation; elements are rounded matrices."""
    def __init__(s,m):
        s.n=len(m); s.a=[[2.0 if i==j else -2*math.cos(math.pi/m[i][j]) if m[i][j] else -2.0 for j in range(s.n)] for i in range(s.n)]
        s.g=[]
        for i in range(s.n):
            M=np.eye(s.n)
            for j in range(s.n): M[i][j]-=s.a[i][j]
            s.g.append(M)
    def key(s,M): return tuple(int(round(x*1e5)) for x in M.flatten())
    def build(s,L):
        e=np.eye(s.n); s.mat={s.key(e):e}; s.len={s.key(e):0}; layer=[s.key(e)]; s.word={s.key(e):()}; s.r={}
        for l in range(1,L+1):
            new=[]
            for k in layer:
                for i in range(s.n):
                    M=s.mat[k]@s.g[i]; q=s.key(M)
                    if q not in s.mat: s.mat[q]=M; s.len[q]=l; s.word[q]=s.word[k]+(i,); new.append(q)
            layer=new
            if not layer: break
        s.e=s.key(e)
        for k in s.mat:
            for i in range(s.n):
                q=s.key(s.mat[k]@s.g[i])
                if q in s.mat: s.r[k,i]=q
        return s
    def mul(s,h,i):
        """h times the basis element of the i-th reflection; h: element -> {power: coefficient}."""
        o=defaultdict(lambda:defaultdict(int))
        for x,p in h.items():
            y=s.r[x,i]; up=s.len[y]>s.len[x]
            for k,c in p.items(): o[y][k]+=c; o[x][k+(1 if up else -1)]+=c
        return o
    def kl(s,L):
        B={s.e:{s.e:{0:1}}}
        for x in sorted(s.word,key=lambda k:s.len[k]):
            w=s.word[x]
            if not w or s.len[x]>L: continue
            y=s.e
            for i in w[:-1]: y=s.r[y,i]
            h=s.mul(B[y],w[-1])
            for z in sorted(h,key=lambda k:-s.len[k]):
                if z==x: continue
                c=h[z].get(0,0)
                if c:
                    for u,p in B[z].items():
                        for k,v in p.items(): h[u][k]-=c*v
            B[x]={u:{k:v for k,v in p.items() if v} for u,p in h.items() if any(p.values())}
        return B
def A(n): return [[1 if i==j else 3 if abs(i-j)==1 else 2 for j in range(n)] for i in range(n)]
H3=[[1,5,2],[5,1,3],[2,3,1]]
def I2(m): return [[1,m],[m,1]]
# polynomials in the simple roots
def padd(f,g,c=1):
    o=dict(f)
    for k,v in g.items(): o[k]=o.get(k,0)+c*v
    return {k:v for k,v in o.items() if abs(v)>1e-10}
def pmul(f,g):
    o={}
    for a,c in f.items():
        for b,d in g.items():
            k=tuple(x+y for x,y in zip(a,b)); o[k]=o.get(k,0)+c*d
    return o
class BS:
    def __init__(s,cox): s.c=cox; s.n=cox.n; s.one={(0,)*s.n:1.0}; s.memo={}
    def var(s,j): return {tuple(int(i==j) for i in range(s.n)):1.0}
    def refl(s,i,f):
        o={}
        for e,c in f.items():
            t={(0,)*s.n:c}
            for j,k in enumerate(e):
                for _ in range(k): t=pmul(t,padd(s.var(j),s.var(i),-s.c.a[i][j]))
            o=padd(o,t)
        return o
    def dem(s,i,f):
        o={}
        for e,c in f.items(): o=padd(o,s.dm(i,e),c)
        return o
    def dm(s,i,e):
        if (i,e) not in s.memo:
            if not any(e): r={}
            else:
                j=next(k for k in range(s.n) if e[k]); g=e[:j]+(e[j]-1,)+e[j+1:]
                r=padd(pmul({(0,)*s.n:s.c.a[i][j]},{g:1.0}),pmul(s.refl(i,s.var(j)),s.dm(i,g)))
            s.memo[i,e]=r
        return s.memo[i,e]
    def form(s,w,a,b):
        f=s.one
        for i,x,y in zip(w,a,b):
            if x and y: f=pmul(f,s.var(i))
            elif not x and not y: f=s.dem(i,f)
            if not f: return 0.0
        return f.get((0,)*s.n,0.0)
    def lef(s,w,rho,z=None):
        """Matrix of left multiplication by rho (values on the coroots), plus z*rho acting before the last factor."""
        E=list(itertools.product((0,1),repeat=len(w))); ix={e:k for k,e in enumerate(E)}; M=np.zeros((len(E),)*2)
        for e in E:
            r=list(rho)
            for p,i in enumerate(w):
                if not e[p]:
                    M[ix[e[:p]+(1,)+e[p+1:]],ix[e]]+=r[i]; c=r[i]; r=[r[j]-c*s.c.a[j][i] for j in range(s.n)]
            if z and not e[-1]: M[ix[e[:-1]+(1,)],ix[e]]+=z*rho[w[-1]]
        return E,M
    def hodge(s,w,rho,z=None):
        """For each degree -i: signature of the Lefschetz form; and whether hard Lefschetz and the signs hold."""
        E,M=s.lef(w,rho,z); d=len(w); G=np.array([[s.form(w,a,b) for b in E] for a in E]); out={}; ok=True; prev=0; expect=0
        for i in range(d,-1,-2):
            I=[k for k,e in enumerate(E) if 2*sum(e)-d==-i]; F=(G@np.linalg.matrix_power(M,i))[np.ix_(I,I)]; assert abs(F-F.T).max()<1e-6
            v=np.linalg.eigvalsh(F); pos,neg=int((v>1e-6).sum()),int((v<-1e-6).sum()); out[-i]=(pos,neg,len(I)); prim=len(I)-prev; prev=len(I)
            expect=expect+(1 if ((d-i)//2)%2==0 else -1)*prim
            if pos+neg<len(I) or pos-neg!=expect: ok=False
        return ok,out
if __name__=='__main__':
    for name,m,L in (('S4',A(3),6),('S5',A(4),10),('H3',H3,15),('triangle group 3,3,4 up to length 7',[[1,3,3],[3,1,4],[3,4,1]],7)):
        c=Cox(m).build(L+(1 if 'up' in name else 0)); B=c.kl(L); mn=min(v for b in B.values() for p in b.values() for v in p.values())
        big=max((sum(p.values()),x,y) for x,b in B.items() for y,p in b.items())
        print(name,len(B),'elements, smallest coefficient',mn,'largest value at 1:',big[0],'for',c.word[big[1]],'and',c.word[big[2]],dict(B[big[1]][big[2]])); assert mn>0
    c=Cox(A(3)).build(6); B=c.kl(6); x=c.e
    for i in (1,0,2,1): x=c.r[x,i]
    print('example 3412:',{c.word[y]:p for y,p in B[x].items() if len(p)>1})
    rho=lambda n:[1+.3*i for i in range(n)]
    for name,m,words in (('I2(5)',I2(5),[(0,1),(0,1,0),(0,1,0,1),(0,1,0,1,0)]),('I2(7)',I2(7),[(0,1,0,1,0,1)]),('S4',A(3),[(1,0,2),(1,0,2,1),(0,1,2,0),(0,1,0,2,1)]),('H3',H3,[(0,1,0,1,2),(0,1,2,1,0)])):
        b=BS(Cox(m))
        for w in words: print(name,w,b.hodge(w,rho(len(m))))
    b=BS(Cox(I2(5)))
    print('s,s',[(z,b.hodge((0,0),[1,1.3],z)) for z in (0,.01,1)])
    for w in ((0,1,0),(0,1,0,1)): print(w,'family',all(b.hodge(w,[1,1.3],z)[0] for z in (0,.1,1,10,1000)))
    # both formulas for the square of the operator on two factors
    for m in (3,4,5,7):
        b=BS(Cox(I2(m))); k=2*math.cos(math.pi/m); a,t=1.0,1.3
        for z in (0,.5,2):
            E,M=b.lef((0,1),[a,t],z); assert abs((M@M)[3,0]-a*(2*t*(1+z)+k*a))<1e-9
            E,M=b.lef((0,0),[a,t],z); assert abs((M@M)[3,0]-2*z*a*a)<1e-9
    print('two-factor formulas agree')
