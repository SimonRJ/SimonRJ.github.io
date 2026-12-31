"""Exhaustive labelled permutations, using the unique order anchored at residue zero."""
from itertools import product,permutations,combinations_with_replacement
from collections import Counter
from math import factorial as fac,prod

def predict(p,P,s):
 h=p//2
 M=max(P)+p+3
 B=Counter()
 for i in range(M,-M-1,-1):
  B[i]=P[i+h]-P[i+h+1]+B[i+p]
 assert all(B[i]==B[-i] and P[i]==sum(B[i+j] for j in range(-h,h+1)) for i in B)
 b=Counter({i:max(0,-B[i]) for i in B})
 S=B[0]+2*B[1]-2*b[2]
 a={i:B[i]+b[i]-b[i-1]-b[i+1] for i in B}
 if min(a.values())<0 or s>S:return None
 d=b.copy()
 d[0]=max(b[0],(s-B[0])//2)
 c={i:B[i]+d[i]-d[i-1]-d[i+1] for i in B}
 f=min(s,c[0]);g=s-f
 u,v,r=(P[0]-s)//2,(c[0]-f)//2,(d[0]-g)//2
 num=fac(s)*2**u*fac(u)*prod(fac(P[i]) for i in P if i>0)
 den=fac(f)*fac(g)*2**(v+r)*fac(v)*fac(r)*prod(fac(c[i])*fac(d[i]) for i in B if i>0)
 assert num%den==0
 return 2*(p-1)*(sum(P.values())//p+sum(b.values()))+(p-1)*max(0,s-abs(B[0])),num//den

def run(p,q,L):
 counts=Counter()
 for pos in combinations_with_replacement(range(L+1),(p*q)//2):
  w=pos+tuple(-i for i in pos)+(0,)*(p*q%2)
  rows=[tuple(i for i,x in enumerate(w) if x%p==j) for j in range(p)]
  if any(len(row)!=q for row in rows):continue
  zeros=[i for i,x in enumerate(w) if x==0]
  for s in range(len(zeros)%2,len(zeros)+1,2):
   I=list(range(len(w)))
   for i,x in enumerate(pos):
    if x:I[i]=i+len(pos);I[i+len(pos)]=i
   for i,j in zip(zeros[s::2],zeros[s+1::2]):I[i]=j;I[j]=i
   counts['systems']+=1
   counts['fixed' if s else 'free']+=1
   best=10**9; cap=Counter()
   for cols in product(*(permutations(row) for row in rows[1:])):
    counts['candidates']+=1
    cycles=list(zip(rows[0],*cols))
    F=[0]*len(w)
    for cyc in cycles:
     for i,j in zip(cyc,cyc[1:]+cyc[:1]):F[i]=j
    if any(F[I[F[i]]]!=I[i] for i in range(len(w))):continue
    counts['admissible']+=1
    V=sum(abs(x-w[F[i]]) for i,x in enumerate(w))
    best=min(best,V)
    if all(max(w[i] for i in c)-min(w[i] for i in c)<=p+1 for c in cycles):cap[V]+=1
   result=predict(p,Counter(w),s)
   if cap:
    counts['feasible']+=1
    assert best==min(cap) and result==(best,cap[best]),(p,w,s,cap,result)
   else:assert result is None,(w,s,result)
 print(p,q,L,dict(sorted(counts.items())),flush=True)
if __name__=='__main__':
 for p,qmax,L in [(3,4,5),(5,3,6),(7,2,7)]:
  for q in range(1,qmax+1):run(p,q,L)
