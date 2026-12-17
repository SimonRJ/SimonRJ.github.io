"""Verify the finite rational polynomial certificate. No optimizer is used."""
from fractions import Fraction as F
from math import comb
import json
def plus(*vectors):
 a=[F(0)]*max(map(len,vectors))
 for p in vectors:
  for i,c in enumerate(p):a[i]+=c
 return a
def scale(p,k):
 return [a*k for a in p]
def prod(p,q):
 a=[F(0)]*(len(p)+len(q)-1)
 for i,c in enumerate(p):
  for j,b in enumerate(q): a[i+j]+=c*b
 return a
def transform(p,a,h):
 # coefficients of p(a+h*x)
 return [sum(c*comb(j,i)*a**(j-i)*h**i for j,c in enumerate(p) if j>=i) for i in range(len(p))]
def segment(p,l,r,depth=0):
 global ct
 ct+=1
 u=transform(p,l,r-l)
 n=len(u)-1
 b=[sum(u[j]*F(comb(i,j),comb(n,j))for j in range(i+1))for i in range(n+1)]
 if min(b)>=0:return
 assert depth<18 and b[0]>=0 and b[-1]>=0,(l,r,float(min(b)))
 mid=(l+r)/2
 segment(p,l,mid,depth+1)
 segment(p,mid,r,depth+1)
def ray(p,l,h):
 # h=+1 for right ray, -1 for left
 q=transform(p,l,h)
 # compactify via x=t/(1-t)
 n=len(q)-1
 u=plus(*([F(0)]*j+[v*comb(n-j,k)*(-1)**k for k in range(n-j+1)] for j,v in enumerate(q)))
 segment(u,F(0),F(1))
mom=[1,0,1,0,3,0,15,0,105]
err=list(map(F,['0','0','.00006','.001','.004','.016','.054','.16','1.03']))
d=F('.137')
w=F('.6')
L=w+F('.11')+F(2,3)+F('.054')
ct=0
minimum=1
cases=json.load(open('cert.json'))
assert len(cases)==56
for ix,(a,b,*tab) in enumerate(cases):
 assert a==190+2*ix and b==(a+2 if a<300 else 10000)
 l,h=F(a,100),F(b,100)
 p=[F(v,10**12*4**i) for i,v in enumerate(tab[:-2])]
 g,e=(F(v,10**12) for v in tab[-2:])
 assert len(p)==9 and min(g,e)>=0
 if a==300:assert g==0
 t1=h+F('.027'); t2=2*l-d
 ray(scale(p,-1),L,-1)
 for m in [F('-.11'),F('.11')]:
  margin=sum(c*((i+1)*mom[i]-m*i*mom[i-1])-abs(c)*((i+1)*err[i]+abs(m)*i*err[i-1]) for i,c in enumerate(p))-e/2000
  minimum=min(minimum,margin)
  assert margin>0
  u=2*l+d-w/2;v=2*h+d-w/2
  mesh=sorted({L,l,u,t2}|({v,t1}if a!=300 else set()))
  assert mesh[0]==L
  for i,base in enumerate(mesh):
   end=mesh[i+1] if i+1<len(mesh) else None
   z=(base+end)/2 if end else base+1
   if z<l: loss=[0]
   elif z<u:loss=scale([-l,1],2*(l+d)/w-1)
   elif z<v or a==300:loss=scale(prod([d-w/2,1],[d-w/2,1]),1/(2*w))
   else:loss=scale([-h,1],2*(h+d)/w-1)
   q=plus(scale([-L,1],e),scale(loss,-e),[g*(int(z>t1)-2*int(z>t2))],prod(p,[m,-1]))
   if end:segment(q,base,end)
   else:ray(q,base,1)
print('Cases',len(cases),'Bernstein tests',ct)
print('Minimum positive residual in millionths, rounded down',int(minimum*10**6))
