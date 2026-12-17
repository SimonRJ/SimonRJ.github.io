import exact
from exact import *
def test(r):
 exact.CURRENT=r
 m,L,J=data(r)
 b=[]
 for n,num,den in [(3,1,1000),(4,3003,1000),(5,15,1000),(6,1505,100),(7,15,100),(8,106,1)]:
  b.append(positive(gap(J,L,n,num,den),m))
 for n,num,den in [(4,2999,1000),(6,1498,100),(8,104,1)]:
  b.append(positive(scale(gap(J,L,n,num,den),-1),m))
 # J2 = L^3 (1-x²)^2 variance times 4
 P=add(J[2],scale(power({(0,0):1,(2,0):-1},2),-4*38**2*L**3))
 b.append(positive(P,m))
 return r,b
if __name__=='__main__':
 from concurrent.futures import ProcessPoolExecutor
 with ProcessPoolExecutor(max_workers=6) as pool:
  for r,b in pool.map(test,range(17,140)):
   assert all(b),(r,b)
   print(r,'ten checks passed',flush=True)
