"""Independent exact convolution using the full list of residual counts at each hook."""
from pathlib import Path
import re
if not __debug__:raise RuntimeError("assertions required")
rows=re.findall(r'theorem share\d+ : row (\d+) (\d+) (\d+) (\d+) (\d+) (\d+)',Path('anc/TableShares.lean').read_text())
assert len(rows)==6
for h,n,d,a,b,z in (map(int,row) for row in rows):
 p=2*h+1
 parts=[1]+[0]*n
 for i in range(1,n+1):
  for j in range(i,n+1):parts[j]+=parts[j-i]
 coeff=[1]+[0]*n
 residual=0
 for i in range(1,d+1):
  out=[0]*(n+1)
  for j in range(n-i*i+1):
   if coeff[j]:
    for e in range(j,n-i*i+1,i):
     u=((e-j)//i+1)%(2*p)
     out[e]+=coeff[j]*(u-p*(u>=p and u%2==1))
  coeff=out
  residual+=coeff[n-i*i]
 assert (parts[n],residual,(2000000*(a-b)+a)//(2*a))==(a,b,z)
 print(p,n,a,b,z)
