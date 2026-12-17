"""Independent upper enclosures. All stored real numbers are scaled by Q."""
from math import factorial,prod
Q=1<<160
def up(a,b):
 assert b>0
 return -((-a)//b)
def mul(a,b):
 assert a>=0 and b>=0
 return up(a*b,Q)
def power(a,k):
 assert a>=0 and k>=0
 z=Q
 while k:
  if k%2:z=mul(a,z)
  k//=2
  if k:a=mul(a,a)
 return z
def exponential(v):
 # exp(v/Q) <= (1-v/(Q*n))^-n
 n=1<<64
 return power(up(Q*Q*n,Q*n-v),n)
from colors import conf
def params(r,rev,b,l):
 if b==4:return min(l*2,15000),min(l//4,800)
 if rev and r==17:
  choices=[(0,1900,90),(3800,2400,98),(5200,2900,100),(7000,3500,100),(10000,4300,104),(16000,5300,106),(25000,6200,106)]
 elif r==17:
  choices=[(0,2450,260),(3600,3150,282),(5000,3800,290),(7000,4550,300),(10000,5450,310),(16000,7100,315),(25000,8500,320)]
 else:
  choices=[(0,2700,300),(3600,3800,330),(5000,4600,350),(7000,5650,355),(10000,7100,370),(16000,9300,385),(25000,12000,390)]
 return max(row for row in choices if row[0]<=l)[1:]
def get(r,rev,b):
 e,m,g=conf(r,rev)
 f={-1:1,0:m+1} if e else {0:1}
 f.update(dict(enumerate(g,1)))
 d=1-e-sum((1 if j%2==0 else -1)*(b-j)*n for j,n in f.items() if j<b)
 k=f[b]-1
 assert f[b+1]-k>=4 and f[b+2]>=3
 return (3 if e else 4),m,g,f,d,k
def small(r,rev,b):
 q,m,g,f,d,k=get(r,rev,b)
 l=2000;maximum=count=0
 for row in open('A'+str(r)+str(rev)):
  i,bits=map(int,row.split())
  assert i==l and bits>0
  h=l+l//256
  a,c=params(r,rev,b,l)
  s=max(1025,l//q)
  if h-b*s+d<0:
   l=h+1;continue
  x=exponential(up(-a*Q,l));t=up(c*Q,l)
  assert power(x,b)<Q-t
  R=exponential(up(a*(h-b*s+d)*Q,l))
  R=mul(R,power(up(l*Q,c),k))
  R=mul(R,power(up(Q*Q,Q-t),s+1))
  for j,n in f.items():
   if j==b: continue
   w=power(x,abs(j-b))
   w+=t if j<b else mul(t,w)
   R=mul(R,power(Q+w if j%2 else up(Q*Q,Q-w),n))
  ratio=up(R*3**m*factorial(m)*h*h*(1<<130),l**m*(1<<bits))
  if ratio>=Q: print('miss',r,rev,b,l,ratio.bit_length()-160);return
  maximum=max(maximum,ratio);count+=1;l=h+1
 assert l>40000
 print(r,rev,b,count,'finite blocks, ratio at most',maximum,'/',Q)
def large(r,rev,b):
 q,m,g,f,d,k=get(r,rev,b)
 a,c=(12000,700) if b==4 else (8200,110) if q==4 else ((11000,320) if r==17 else (20000,400))
 assert b*a*(40000-c)>c*40000
 D=sum(g[1::2]);J=sum(g[0::2])-(q==4)
 prodj=prod(j**g[j-1] for j in range(2,len(g)+1,2))
 assert D+m==k+sum(v for j,v in f.items() if j!=b and j%2==0)
 assert min(D,J)>3000
 extra=180000
 maximum=0
 for h in range(100):
  low=h*Q//4000000;high=up((h+1)*Q,4000000)
  R=exponential(a*(up((q-b)*Q,q)+d*high)+up(c*(up(Q,q)+high)*Q,Q-c*high))
  R=up((R<<extra)*a**3,c**k)
  for j,n in f.items():
   if j==b:continue
   p=a*abs(j-b)
   w=exponential(-p*low)
   v=c*(w if j>b else Q)
   if j%2: term=Q+w+mul(v,high)
   else:
    bound=(Q-exponential(-p*high))*Q//high-v
    term=up(Q*Q,bound)
   shift=max(0,161-term.bit_length()); R=up(R*power(term<<shift,n),Q<<(shift*n))
  ratio=up(R*D**D*prodj*factorial(m)*8**m*10**18*1000**D,2718**D*2**(extra+J))
  if ratio>=Q: print('misslarge',r,rev,b,h,ratio.bit_length()-160);return
  maximum=max(maximum,ratio)
 print(r,rev,b,"100 reciprocal intervals, ratio at most",maximum,"/",Q)
if __name__=='__main__':
 for r,rev,b in [(17,0,2),(18,0,2),(18,1,2),(17,1,2),(17,1,4)]:
  small(r,rev,b)
  large(r,rev,b)
