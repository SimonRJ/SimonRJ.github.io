from math import comb
from fractions import Fraction as F
from sympy import divisors,mobius
def labels(r):
 return [sum((-1)**((d+1)*(j//d))*int(mobius(d))*comb(r//d,j//d) for d in divisors(r) if j%d==0)//r for j in range(r+1)]
def check(r):
 g=labels(r);m=sum(g)//2
 B=[sum(n*(2*j-r)**k for j,n in enumerate(g)) for k in range(9)]
 C=[sum(n*(2*j-r)**k*(-1)**j for j,n in enumerate(g)) for k in range(9)]
 return m,B,C
from math import factorial,prod,lcm
from functools import cache
def add(*args):
 y={}
 for a in args:
  for k,v in a.items():y[k]=y.get(k,0)+v
 return {k:v for k,v in y.items() if v}
def scale(x,s):return {k:v*s for k,v in x.items()}
def mul(a,b,reduce=False):
 y={}
 for (i,j),v in a.items():
  for (k,l),w in b.items():
   ij=(i+k,j+l)
   z=v*w
   if reduce and j+l==2:
    ii=(i+k+2,0);y[ii]=y.get(ii,0)+4*z
    ij=(i+k,0)
   y[ij]=y.get(ij,0)+z
 return {k:v for k,v in y.items() if v}
one={(0,0):1};X={(1,0):1};Y={(0,1):1}
def power(a,n):
 p=one
 for i in range(n):p=mul(p,a)
 return p
def dif(a):
 return add(*[add(mul({(i,j):p*i},Y,True),{(i+2,0):4*j*p}) for (i,j),p in a.items()])
def raw(B,C):
 U=X;V={(0,1):F(1,2),(0,0):F(-1,2)}
 S=[{}];T=[one]
 for i in range(1,len(B)):
  S.append(add(scale(U,B[i]),scale(V,C[i])))
  U,V=dif(U),dif(V)
  T.append(add(*(scale(mul(S[j],T[i-j],True),comb(i-1,j-1)) for j in range(1,i+1))))
 return T
def data(r):
 m,B,C=check(r);h=2*m
 T=raw(B,C)
 H=[one];V=[Y]
 for i in range(8):
  H.append(add(mul(X,H[i]),scale(V[i],F(-i,h))))
  V.append(scale(add(mul(X,V[i]),scale(H[i],F(-i,h)),scale(mul(X,H[i+1]),F(-4*(i+1),h))),F(h*h,h*h-4*(i+1)**2)))
 E=[add(*(scale((H,V)[j][i],z) for (i,j),z in A.items())) for A in T]
 D={(0,0):1,(2,0):-1}
 v={(0,0):1,(2,0):1,(1,1):F(-2,h)}
 W=[add(*(scale(mul(mul({(i,0):1},power(v,j)),power(D,n-i-j)),z) for (i,j),z in A.items())) for n,A in enumerate(E)]
 L=lcm(*(x.denominator for a in W for x in a.values()))
 W=[{k:int(x*L) for k,x in a.items()} for a in W]
 J=[add(*(scale(mul(a,power(scale(W[1],-1),n-i)),comb(n,i)*L**i) for i,a in enumerate(W[:n+1]))) for n in range(9)]
 # contains L**(n+1)
 return m,L,J
def gap(J,L,n,num,den,side=1):
 if n%2==0:
  return add(scale(power(J[2],n//2),num),scale(J[n],-den*L**(n//2-1)*side))
 return add(scale(power(J[2],n),num**2),scale(mul(J[n],J[n]),-(den**2)*L**(n-2)))
def positive(P,m,debug=False):
 m=F(2*m,max(41,6144//CURRENT+1))
 a0,b0=(m+1).denominator,(m+1).numerator
 # x=(x0+y)/(1+y), delta=z/(1+z)
 A=max(i for i,j in P)
 B=max(j for i,j in P)
 R=[[0]*(B+1) for i in range(A+1)]
 for (i,j),x in P.items():
  for a in range(i+1):
   for b in range(A-i+1):
    R[a+b][j]+=x*a0**(i-a)*b0**(A-i+a)*comb(i,a)*comb(A-i,b)
 test=[]
 for i in range(A+1):
  for j in range(B+1):
   if sum(R[i][k]*comb(B-k,j-k) for k in range(j+1))<0:test.append((i,j))
 if debug and test:print(test[:8])
 return not test
