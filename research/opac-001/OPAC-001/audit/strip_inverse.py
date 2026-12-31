"""Independent integer tests for Section 8. Blank slots and zero pairs differ."""
from itertools import product
from random import Random
from math import isqrt
rng=Random(2901)
def area(x):return len(x)**2+sum(i*(a+b) for i,(a,b) in enumerate(x,1))
def test(x,m,B,digits):
 k=len(digits);R=8*m+1;C=B*R**4;A=30+8*C
 n=area(x);assert n>=4*(A*k)**2
 y=[]
 for j,r in enumerate(digits):
  sig=r;qs=[]
  for i in reversed(range(4*j,4*j+4)):
   e=q=0
   if i<len(x):
    a,b=x[i];q,t=divmod(a+b,4)
    e=1+t+4*(m+a-b);assert 0<e<R
   sig=sig*R+e;qs.insert(0,q)
  assert 0<=sig<C
  y.extend([(sig,0),tuple(qs[:2]),tuple(qs[2:])])
 y+=x[4*k:]
 gap=n-area(y);assert gap>=0
 y[0]=(y[0][0],gap);assert area(y)==n
 z=[];out=[];blank=False
 for i in range(0,3*k,3):
  sig=y[i][0]
  for q in y[i+1]+y[i+2]:
   sig,e=divmod(sig,R)
   if not e:blank=True;assert q==0;continue
   assert not blank
   d,t=divmod(e-1,4);d-=m;s=4*q+t
   assert (s+d)%2==0 and s>=abs(d)
   z.append(((s+d)//2,(s-d)//2))
  out.append(sig)
 assert z+y[3*k:]==x and out==digits

count=0
for k,m,B in product((1,2,3,8),(1,2,14,85),(1,2,5)):
 A=30+8*B*(8*m+1)**4
 for D in sorted({1,2,3,4,4*k-1,4*k,4*k+1,6*k}):
  for t in range(25):
   x=[]
   for i in range(D):
    a=rng.randrange(5) if t else 0
    d=rng.randrange(1-m,m) if t else 0
    x.append((a+max(d,0),a+max(-d,0)))
   j=rng.randrange(D)
   q=4*(A*k)**2-area(x)
   inc=(q+2*j+1)//(2*j+2)
   x[j]=tuple(v+inc for v in x[j])
   test(x,m,B,[rng.randrange(B) for _ in range(k)]);count+=1
print('Compression inverses',count)
count=0
for B in (1,2,3,8):
 Q=84*B
 seen=set()
 for j,sign,d,r,lead in product((2,3,4),(-1,1),range(-13,14),range(B),(1,2,Q)):
  x=[(max(d,0),max(-d,0))]+[(0,0)]*(j-2)+[(0,Q+lead) if sign<0 else (Q+lead,0)]
  y=x.copy();a=j-2+3*(14+d+28*r)
  y[0]=(a,sum(x[0])+j*Q-a);y[-1]=(0,lead) if sign<0 else (lead,0)
  assert min(y[0])>=0 and area(y)==area(x) and tuple(y) not in seen
  seen.add(tuple(y))
  u,v=divmod(y[0][0],3);i=v+2;digit,delta=divmod(u,28)
  s=sum(y[0])-i*Q;delta-=14
  y[0]=((s+delta)//2,(s-delta)//2)
  a,b=y[i-1];y[i-1]=(a+Q,b) if a>b else (a,b+Q)
  assert y==x and digit==r
  count+=1
print('First failure inverses',count)
