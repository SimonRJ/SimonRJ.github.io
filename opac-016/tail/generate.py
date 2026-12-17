from fractions import Fraction as Q
import numpy as np
from scipy.optimize import linprog
def go(l,h,m1,m2,w=.6,eps=.11,step=.005):
 z=np.linspace(-13,13,int(26/step)+1)
 z=np.r_[z,h+.027,2*l-eps-.027] if h<10 else z
 moments=np.array([1,0,1,0,3,0,15,0,105])
 errors=np.array([0,0,.00006,.001,.004,.016,.054,.16,1.03])
 M=np.arange(9)
 z=np.r_[z,w+eps+2/3+.054,l]
 X=np.array([(z/4)**i for i in range(9)]).T
 d=eps+.027
 L=w+eps+2/3+.054
 rows=[];bounds=[]
 for m in [m1,m2]:
  mu=(M+1)*moments-M*m*np.roll(moments,1)
  A=(M+1)*errors+M*abs(m)*np.roll(errors,1)
  G=((z>h+.027+1e-8).astype(float)-2*(z>=2*l-eps-.027-1e-8))/np.where(z>1,z-m,1)
  if h>10:G*=0
  hh=np.minimum(h,np.maximum(l,(z+w/2-d)/2))
  loss=(2*(hh+d)/w-1)*np.maximum(z-hh,0)
  F=(np.maximum(z-L,0)-loss)/np.where(z>1,z-m,1)
  rows.append(np.c_[X,-X,-G,-F,np.zeros(len(z))])
  bounds.append(np.zeros(len(z)))
  rows.append(np.r_[(np.concatenate([-mu+A,mu+A])/np.tile(4.**M,2)),0,.0005,1].reshape((1,-1)))
  bounds.append([0])
 b=linprog(np.r_[np.zeros(20),-1],A_ub=np.vstack(rows),b_ub=np.concatenate(bounds),bounds=18*[(0,None)]+2*[(0,1)]+[(None,None)],method='highs')
 if b.success:
  c=b.x[:9]-b.x[9:18]
  return -b.fun,c,b.x[18],b.x[19]
 return -100,None,None,None

if __name__=='__main__':
 for l,h in [(1.88,1.95),(1.95,2.05),(2.05,2.15),(2.15,2.3),(2.3,2.5),(2.5,3),(3,100)]:
  for m1,m2 in [(-.11,.11),(-.11,-.09),(.09,.11)]:
   q,c,g,e=go(l,h,m1,m2)
   print(l,h,m1,m2,q,g,e,flush=True)
