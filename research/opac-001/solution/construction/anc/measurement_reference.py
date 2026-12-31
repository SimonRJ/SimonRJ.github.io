"""Reference evaluator. Table access substitutes for one call to the signed walk."""
import ast,sys,statistics,functools
from collections import defaultdict
if not __debug__: raise RuntimeError("assertions required")
graphs=defaultdict(dict)
for line in open(sys.argv[1]):
 p,n,r,data=line.split(' ',3)
 x,ys=ast.literal_eval(data)
 graphs[int(p),int(n),int(r)][tuple(x)]=[(tuple(y),i) for y,i in ys]
def query(F,G,x,side,d):
 seen=[set(),set()]
 @functools.lru_cache(None)
 def wire(t,b,x,i):
    if t==0:
        y,j=(G[x,i] if b else F[x][i])
        seen[b].add(x); seen[1-b].add(y)
        return y,j
    while True:
        y,j=wire(t-1,b,x,i)
        v=partner(t-1,1-b,y)
        if v is None:return y,j
        x,i=v,j
 @functools.lru_cache(None)
 def partner(t,b,x):
    if b:
        for j in range(d):
            y,i=wire(t,1,x,j)
            if i==0:return y
        return None
    y,j=wire(t,0,x,0)
    return y if partner(t,1,y)==x else None
 for t in range(len(F)):
    y=partner(t,side,x)
    if y is not None:return y,seen
 raise AssertionError
vis=defaultdict(list);memo={};cycles={}
for (p,n,r),F in sorted(graphs.items()):
 G={z:(x,i) for x,row in F.items() for i,z in enumerate(row)}
 K=len(F)
 rev=graphs[p,n,(r+1)%p]
 d=5 if p==5 else 14
 assert len(G)==d*K and len(rev)==K
 f={}
 for b,rows in enumerate([F,rev]):
    for x in rows:
        y,touched=query(F,G,x,b,d);m=len(touched[b]);memo[p,n,r,b,x]=(y,touched)
        vis[p,n,K,b].append(m)
        if b:assert f[y]==x
        else:f[x]=y
for key,ns in vis.items():
 p,n,k,b=key
 assert len(ns)==p*k
 print(p,n,k,'inverse' if b else 'forward',len(ns),statistics.median(ns),max(ns),round(100*statistics.median(ns)/k,2),round(100*max(ns)/k,2))
def J(x):return tuple(sum(t>=i for t in x) for i in range(1,x[0]+1))
def rank(x):return x[0]-len(x)
def turn(p,n,r,x,step):
    seen={x}
    def move(i,b,x):
        y,S=memo[p,n,i,b,x]
        seen.update(S[0]);seen.update(S[1])
        return y
    def reflect(x):
        y=J(x);seen.add(y);return y
    if 2*r>p:x=reflect(x)
    for i in reversed(range(min(r,p-r))):x=move(i,1,x)
    if 2*r>p:x=reflect(x)
    t=(r+step)%p
    if 2*t>p:x=reflect(x)
    for i in range(min(t,p-t)):x=move(i,0,x)
    if 2*t>p:x=reflect(x)
    assert rank(x)%p==t
    return x,sum(rank(y)%p==r for y in seen)
for p,n in sorted({(p,n) for p,n,r in graphs}):
 k=len(graphs[p,n,0])
 for step in [1,-1]:
    costs=[]
    for r in range(p):
        for x in graphs[p,n,r]:
            y,m=turn(p,n,r,x,step)
            assert turn(p,n,(r+step)%p,y,-step)[0]==x
            costs.append(m)
    if step==1:cycles[p,n,k]=costs
    print(p,n,k,'cycle',step,len(costs),statistics.median(costs),max(costs),round(100*statistics.median(costs)/k,2),round(100*max(costs)/k,2))
def encode(l):
 return hex(sum(x<<(16*i) for i,x in enumerate(l)))
with open('AccessData.lean','w') as out:
 print('import Logged\nnamespace Logged',file=out)
 for (p,n,k),z in cycles.items():
  for j,l in enumerate((vis[p,n,k,0],vis[p,n,k,1],z)):
   assert min(l)>0 and max(l)==k
   print(f'def log{n}_{j} : Nat := {encode(l)}',file=out)
 print('end Logged',file=out)
