"""Independent enumeration. Each zero-residue object indexes one row.
Permute the positive-residue columns, modulo ties. Reversal then determines
all the negative-residue columns. No orbit templates are used to search."""
from itertools import combinations_with_replacement as comb, permutations,product
from collections import Counter
from math import factorial as fac, prod
def evaluate(p,m,anchor,cols):
 h=p//2
 hist=Counter(anchor)
 for col in cols:
  hist.update(col)
  hist.update(-x for x in col)
 R=max(hist)+p
 B=Counter()
 for i in range(R,-R-1,-1):
  B[i]=hist[i+h]-hist[i+h+1]+B[i+p]
 assert all(hist[i]==sum(B[i-j] for j in range(-h,h+1)) for i in range(-R,R+1))
 b=Counter({i:max(-v,0) for i,v in B.items()})
 a=Counter({i:v+b[i]-b[i-1]-b[i+1] for i,v in B.items()})
 S=B[0]+2*B[1]-2*b[2]
 base=2*(p-1)*(m+sum(b.values()))
 def cost(rows):
  W=J=V=E=0
  for row in rows:
   w=max(row)-min(row)
   jumps=[abs(x-y) for x,y in zip(row,row[1:]+row[:1])]
   W=max(W,w);J=max(J,max(jumps));V+=sum(jumps);E+=w>p-1
  return W,J,V,E
 free=cost(zip(anchor,*cols,*(tuple(-x for x in reversed(c)) for c in reversed(cols))))
 ok=min(a.values())>=0
 assert ok==(free[0]<=p+1)
 if ok:
  assert S==a[0]+b[0]+2*a[1] and 0<=S<=hist[0] and free[2]==base
 choices=[sorted(set(permutations(c))) for c in cols]
 counts=Counter(histograms=1)
 possible=[]
 for s in range(hist[0]%2,hist[0]+1,2):
  swap=list(reversed(range(m)))
  l=(m-s)//2
  swap[l:l+s]=range(l,l+s)
  assert all(anchor[swap[j]]==-anchor[j] for j in range(m))
  witness=0
  best=[10**9]*4
  counts['instances']+=1
  for ordered in product(*choices):
   rev=[tuple(-c[j] for j in swap) for c in ordered[::-1]]
   costs=cost(zip(anchor,*ordered,*rev))
   counts['profiles']+=1
   for j in range(3):best[j]=min(best[j],costs[j])
   if costs[0]<=p+1:best[3]=min(best[3],costs[3])
   if costs[0]<=p+1 and costs[1]<=p+1 and costs[2]==base+(p-1)*max(0,s-abs(B[0])) and costs[3]==sum(b.values())+max(0,s-abs(B[0]))//2:
    witness+=1
  price=(p-1)*max(0,s-abs(B[0]))
  assert best[2]>=base+price
  assert (best[0]<=p+1)==(ok and s<=S)
  if best[0]<=p+1:
   possible.append(s)
   counts['feasible']+=1
   counts['surcharge']+=int(price>0)
   D=sum(b.values())+price//(2*(p-1))
   assert best==[p+1 if D else p-1]*2+[base+price,D] and witness>0
   # Compare the proposed counting refinement with labelled assignments.
   t=price//(2*(p-1))
   c=a.copy()
   d=b.copy()
   c[0]+=t
   d[0]+=t
   c[1]-=t
   c[-1]-=t
   f=min(s,c[0])
   g=s-f
   u=(hist[0]-s)//2
   v=(c[0]-f)//2
   z=(d[0]-g)//2
   num=fac(s)*2**u*fac(u)*prod(fac(hist[i]) for i in hist if i>0)
   den=fac(f)*fac(g)*2**(v+z)*fac(v)*fac(z)*prod(fac(c[i])*fac(d[i]) for i in B if i>0)
   labels=prod(fac(k) for col in cols for k in Counter(col).values())
   assert witness*labels*den==num
   counts['labelled_optima']+=witness*labels
  elif ok:counts['threshold_rejections']+=1
 assert possible==(list(range(hist[0]%2,S+1,2)) if ok else [])
 return counts
for p,m in [(3,2),(3,3),(3,4),(5,2),(5,3),(5,4),(7,2),(7,3),(9,2),(11,2),(13,2)]:
 totals=Counter()
 for k in range(m//2+1):
  anchor=(-p,)*k+(0,)*(m-2*k)+(p,)*k
  for cols in product(*(comb((i-p,i,i+p) if p<=7 else (i-p,i),m) for i in range(1,p//2+1))):
   totals.update(evaluate(p,m,anchor,cols))
 print(p,m,dict(totals),flush=True)
