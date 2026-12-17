# Independent exhaustive check: hook rows of every partition of n are unimodal, n <= NMAX.
import sys; sys.path.insert(0,'/home/claude/work')
from model import raw_block, polymul, hook_from_raw, unimodal
from functools import lru_cache
NMAX=int(sys.argv[1])
rb=lru_cache(None)(lambda r,s: tuple(raw_block(r,s)))
def parts(n, maxr):
    if n==0: yield {}; return
    for r in range(min(n,maxr),0,-1):
        for s in range(n//r,0,-1):
            for rest in parts(n-r*s, r-1):
                d=dict(rest); d[r]=s; yield d
total=0; bad=[]
for n in range(1,NMAX+1):
    cnt=0
    for lam in parts(n,n):
        E=[1]
        for r,s in sorted(lam.items()): E=polymul(E,list(rb(r,s)))
        H=hook_from_raw(E)
        if not unimodal(H): bad.append(lam)
        cnt+=1
    total+=cnt
    print(n,cnt,'failures so far',len(bad),flush=True)
print('checked',total,'partitions; failures:',bad[:5])
