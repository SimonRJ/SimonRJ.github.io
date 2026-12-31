from ast import literal_eval
from collections import defaultdict
from sys import stdin
if not __debug__: raise RuntimeError("Assertions required")
rows=defaultdict(dict)
for line in stdin:
    p,n,r,data=line.split(' ',3)
    p,n,r=map(int,(p,n,r))
    x,ys=literal_eval(data)
    assert sum(x)==n and (x[0]-len(x))%p==r and tuple(x) not in rows[p,n,r]
    rows[p,n,r][tuple(x)]=[(tuple(y),i) for y,i in ys]
for p,n,k in [(5,4,1),(5,9,6),(5,14,27),(5,19,98),(5,24,315),(7,5,1)]:
    d=5 if p==5 else 14
    counts=[]
    for r in range(p):
        a=rows[p,n,r]
        b=rows[p,n,(r+1)%p]
        assert len(a)==len(b)==k and all(len(v)==d for v in a.values())
        assert {z for v in a.values() for z in v}=={(y,i) for y in b for i in range(d)}
        g=defaultdict(set)
        for x,v in a.items():
            for y,i in v:
                g[x].add(y)
                g[y].add(x)
        rem=set(g)
        sizes=[]
        while rem:
            todo=[rem.pop()]
            size=0
            while todo:
                u=todo.pop()
                size+=1
                more=g[u]&rem
                todo.extend(more)
                rem-=more
            sizes.append(size)
        counts.append(sizes)
    print(p,n,k,counts)
