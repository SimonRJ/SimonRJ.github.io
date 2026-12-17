from fractions import Fraction as F
from math import factorial,comb
from colors import conf
def one(r,rev):
 e,m,g=conf(r,rev)
 if not e:g[0]-=1
 assert min(g[5],g[7])>=1144 and g[4]>=728
 assert sum((-1)**j*j*n for j,n in enumerate(g,1))>=-1
 assert sum(j*j*n*(1 if j%2 else -1) for j,n in enumerate(g,1))>=-14
 for k in range(8500,10000):
  l=F(k,10000);h=F(k+1,10000);d=1-l
  n=I=U=V=Z=J=W=0
  for j,a in enumerate(g,1):
   b=l**j;c=h**j
   if j%2:
    n+=a*d*c/(1+b)
    I+=j*a*(1-h)*b/(1+c)
    w=a*c*d*d/(1+b)**2
    V+=j*j*a*b*(1-h)**2/(1+c)**2
    Z+=j**3*w*d*F(107,100)
   else:
    dl=(1-b)/d;dh=sum(h**u for u in range(j))
    n+=a*c/dl
    I+=j*a*b/dh
    w=a*c/dl**2
    V+=j*j*a*b/dh**2
    Z+=j**3*w*(1+c)/dl
   U+=j*j*w
   W+=w; J+=j*w
  # U upper bound for delta^2 T^2, V lower
  assert V>=59**2 and U<=87**2
  if k==8500:assert sum(j*a*l**j/(1-(-l)**j) for j,a in enumerate(g,1))<40000
  even=sum(j*j*a*l**j/(sum(h**u for u in range(j))**2) for j,a in enumerate(g,1) if j%2==0)
  assert 10*even>=7*U
  assert I>=2600 and 5*n<=I
  assert sum(g)<16000  # hence delta*i <= 15 sum f_j <240000
  assert Z*Z < (6*F(12,1000))**2*V**3
  X=I/3-n
  assert X>=330
  assert m*d/X<=F(5,1000) and m/X<=F(3,100)
  assert (m*J*F(107,100))**2 <= F(21,100)**2*V*X*X
  assert m*m*(I*d/3+2*d*d+W*F(115,100))/(2*X*X*(1-m/X))<=F(65,1000)
 print(r,rev,"1500 angular boxes passed",flush=True)
if __name__=='__main__':
 for r,rev in [(17,0),(18,0),(18,1),(17,1)]:one(r,rev)
