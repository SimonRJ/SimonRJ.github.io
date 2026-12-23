"""Checks for the Stanley-02 page: areas, volumes, signatures and toric h-numbers."""
import itertools,random
from fractions import Fraction as F
from math import comb
import numpy as np
random.seed(2)
det=lambda *v:round(np.linalg.det(np.array(v,float)),9)
# plane: rays u_i in cyclic order, a function is given by its values at the rays
def fan2(r):
    a=sorted(random.uniform(0,2*np.pi) for _ in range(r))
    g=[(a[(i+1)%r]-a[i])%(2*np.pi) for i in range(r)]
    return [np.array([np.cos(t),np.sin(t)]) for t in a] if max(g)<3 else fan2(r)
def ev(rays,cones,fs):
    """sum over cones of the product of the functions divided by Phi, at a random point"""
    n=len(rays[0]);x=np.array([random.uniform(-1,1) for _ in range(n)])
    s=0
    for c in cones:
        M=np.array([rays[i] for i in c],float);inv=np.linalg.inv(M);D=abs(np.linalg.det(M))
        coord=x@inv  # coordinates of x in the cone basis
        p=1
        for f in fs: p*=sum(f[i]*t for i,t in zip(c,coord))
        s+=p/(np.prod(coord)*D**1) # facet functions coord_i, wedge length 1/D
    return s
def sig(M): e=np.linalg.eigvalsh(M);return int((e>1e-7).sum()),int((e<-1e-7).sum()),int((abs(e)<=1e-7).sum())
for r in range(3,9):
    R=fan2(r);C=[(i,(i+1)%r) for i in range(r)];I=np.eye(r)
    G=np.array([[ev(R,C,[I[i],I[j]]) for j in range(r)] for i in range(r)]);G2=np.array([[ev(R,C,[I[i],I[j]]) for j in range(r)] for i in range(r)])
    assert abs(G-G2).max()<1e-6
    l=np.ones(r)
    # polygon u.x<=1: vertices between neighbouring rays
    V=[np.linalg.solve(np.array([R[i],R[(i+1)%r]]),[1,1]) for i in range(r)]
    area=sum(V[i][0]*V[(i+1)%r][1]-V[i][1]*V[(i+1)%r][0] for i in range(r))/2
    assert abs(l@G@l-2*area)<1e-6 and sig(G)==(1,r-3,2),(r,sig(G),l@G@l,area)
print('plane: <l,l> is twice the area and the signature is (1, r-3) for r = 3..8')
def form3(R,C,l,B):
    return np.array([[ev(R,C,[l,a,b]) for b in B] for a in B])
# octahedron fan, cube fan (square cones split at their centres)
oct_=[np.array(v,float) for v in [(1,0,0),(-1,0,0),(0,1,0),(0,-1,0),(0,0,1),(0,0,-1)]]
C=[(a,b,c) for a in (0,1) for b in (2,3) for c in (4,5)]
G=form3(oct_,C,np.ones(6),np.eye(6));print('octahedron fan:',sig(G),'<l,l,l> =',round(ev(oct_,C,[np.ones(6)]*3),6),'= 6 x volume of the cube of side 2')
cube=[np.array(v,float) for v in itertools.product((1,-1),repeat=3)];cent=[];C=[];avg=[]
for ax in range(3):
    for s in (1,-1):
        k=len(cube)+len(cent);v=np.zeros(3);v[ax]=s;cent.append(v)
        q=[i for i in range(8) if cube[i][ax]==s];avg.append(q)
        for a,b in itertools.combinations(q,2):
            if abs(cube[a]-cube[b]).sum()==2: C.append((k,a,b))
R=cube+cent
ext=lambda f:np.array(list(f)+[sum(f[i] for i in q)/4 for q in avg])
B=[ext(e) for e in np.eye(8)];l=ext(np.ones(8));G=form3(R,C,l,B)
print('cube fan (square cones):',sig(G),'<l,l,l> =',round(ev(R,C,[l]*3),6),'= 6 x volume of the octahedron',4/3)
# toric h-numbers from vertex sets of facets
def faces(facets):
    S={frozenset(f) for f in facets};A=set(S)
    while True:
        N={a&b for a in A for b in S}|A
        if N==A: return A
        A=N
def toric(facets,dim):
    L=faces(facets);L.add(frozenset());V=frozenset().union(*facets)
    d={frozenset():-1}
    for f in sorted(L,key=len):
        if f: d[f]=1+max(d[x] for x in L if x<f and x in d)
    mul=lambda p,q:[sum(p[i]*q[k-i] for i in range(len(p)) if 0<=k-i<len(q)) for k in range(len(p)+len(q)-1)]
    pw=lambda k:[comb(k,i)*(-1)**(k-i) for i in range(k+1)]
    g={}
    def h(below,D):
        t=[0]*(D+1)
        for f in below:
            for i,c in enumerate(mul(g[f],pw(D-1-d[f]))): t[i]+=c
        return t
    for f in sorted(L,key=lambda f:d[f]):
        if not f: g[f]=[1];continue
        hh=h([x for x in L if x<f],d[f]);g[f]=[hh[0]]+[hh[i]-hh[i-1] for i in range(1,d[f]//2+1)]
    return h(L,dim)
def cubef(n): P=list(itertools.product((0,1),repeat=n));return [[i for i,p in enumerate(P) if p[a]==s] for a in range(n) for s in (0,1)]
def cross(n): return [[2*i+b for i,b in enumerate(c)] for c in itertools.product((0,1),repeat=n)]
pyr=lambda fs:[list(f)+['a'] for f in fs]+[sorted(set().union(*fs))]
prism=lambda k:[[i,(i+1)%k,i+k,(i+1)%k+k] for i in range(k)]+[list(range(k)),list(range(k,2*k))]
print('toric h:')
T={'tetrahedron':([[0,1,2],[0,1,3],[0,2,3],[1,2,3]],3),'octahedron':(cross(3),3),'cube':(cubef(3),3),'square pyramid':(pyr(cubef(2)),3),'triangular prism':(prism(3),3),'hexagonal prism':(prism(6),3),
 '4-cube':(cubef(4),4),'4-cross':(cross(4),4),'pyramid over cube':(pyr(cubef(3)),4),'5-cube':(cubef(5),5),'6-cube':(cubef(6),6)}
c24=[v for v in itertools.product((-1,0,1),repeat=4) if sum(map(abs,v))==2]
nf=[v for v in itertools.product((-1,0,1),repeat=4) if sum(map(abs,v))==1]+[tuple(x/2 for x in v) for v in itertools.product((-1,1),repeat=4)]
T['24-cell']=([[i for i,p in enumerate(c24) if abs(sum(a*b for a,b in zip(p,u))-1)<1e-9] for u in nf],4)
for k,(f,d) in T.items():
    h=toric(f,d);assert h==h[::-1] and all(h[i]<=h[i+1] for i in range(d//2));print('  ',k,h)
