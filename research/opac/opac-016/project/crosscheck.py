"""Compare the Lean and Python data, and fill the finite prefix of the relative colour estimate."""
from pathlib import Path
from math import comb, gcd
from sympy import mobius, divisors
import json, re
data=json.loads(Path('tail/cert.json').read_text())
lean=[]
for line in Path('TailTable.lean').read_text().splitlines():
    if re.match(r'^\s*⟨[0-9]+, [0-9]+, \[',line):
        lean.append([int(s) for s in re.findall(r'-?\d+',line)])
assert len(data)==56 and data==lean
print('56 integer records agree exactly')
n=0
for r in range(13,40):
    f=[]
    for j in range(r+1):
        q=sum(int(mobius(d))*(-1)**(j+j//d)*comb(r//d,j//d) for d in divisors(gcd(r,j)))
        assert q%r==0 and q>=0
        f.append(q//r)
        if 0<j<r:
            assert (r-1)*abs(q-comb(r,j)) <= comb(r,j)
            n+=1
    assert f[0]==f[-1]==0 and sum(f[::2])==sum(f[1::2])
print('Relative coefficient bound for r = 13 through 39 passed at',n,'internal indices')
