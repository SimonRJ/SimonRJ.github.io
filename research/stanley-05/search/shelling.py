"""Shelling orders of the two small complexes with the smallest new face of every step."""
import itertools,sys,random,collections
sys.setrecursionlimit(10000)
SM='0123 0126 0137 0167 0236 0256 0347 0567 1237 1246 1357 1567 2346 2347'.split()
BA='0157 0358 0478 0578 1268 1278 1568 1578 2347 2356 2367 2678 3456 3458 3467 4568 4678'.split()
def R(F,prev):
    # minimal new face if unique, else None
    new=[frozenset(s) for r in range(5) for s in itertools.combinations(sorted(F),r) if not any(set(s)<=P for P in prev)]
    m=frozenset.intersection(*new) if new else None
    return m if m in new else None
def shell(fs):
    fs=[frozenset(f) for f in fs]; dead=set()
    def go(order,rest):
        if not rest: return order
        k=frozenset(rest)
        if k in dead: return None
        for F in sorted(rest,key=lambda f:sorted(f)):
            r=R(F,order) if order else frozenset()
            if r is not None and len(r)<=2:
                x=go(order+[F],rest-{F})
                if x: return x
        dead.add(k); return None
    return go([],set(fs))
def closure(fs): return {frozenset(s) for f in fs for r in range(len(f)+1) for s in itertools.combinations(f,r)}
for n,fs in (('small',SM),('ball',BA)):
    o=shell(fs); print(n,'shelling',bool(o))
    if not o: continue
    prev=[]; tab=[]
    for F in o: r=R(F,prev) if prev else frozenset(); tab.append((''.join(sorted(F)),''.join(sorted(r)))); prev.append(F)
    print(tab, collections.Counter(len(r) for _,r in tab))
    S=closure(fs); cnt=collections.Counter(h for F,r in tab for h in S if set(r)<=h<=set(F)); print('intervals partition',set(cnt.values())=={1} and len(cnt)==len(S))
