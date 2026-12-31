"""Exhaustive finite comparison using orbit types and their reflections, no quotient in oracle."""
from itertools import product,combinations_with_replacement
from collections import Counter,defaultdict
def audit(p,radius,maximum):
    h=p//2
    weights=range(-radius,radius+1)
    words=list(product(*[[w for w in weights if w%p==i] for i in range(p)]))
    def mirror(w):return tuple(-w[-i] for i in range(p))
    fixed=[w for w in words if mirror(w)==w]
    pairs=[(w,mirror(w)) for w in words if w<=mirror(w)]
    oracle={}
    cases=0
    for n in range(1,maximum+1):
        for t in range(n//2+1):
            s=n-2*t
            for f in combinations_with_replacement(fixed,s):
                for m in combinations_with_replacement(pairs,t):
                    rows=f+sum(m,())
                    key=(tuple(sorted(sum(rows,()))),s)
                    gaps=[max(w)-min(w) for w in rows]
                    jump=[abs(w[i]-w[i-1]) for w in rows for i in range(p)]
                    metrics=(max(gaps),max(jump),sum(jump),sum(g>p-1 for g in gaps) if max(gaps)<=p+1 else 10**9)
                    mins,att=oracle.setdefault(key,(metrics,set()))
                    att.add(metrics)
                    oracle[key]=(tuple(map(min,mins,metrics)),att)
                    cases+=1
    feasible=oldFails=0
    for (bag,s),(mins,att) in oracle.items():
        a=Counter(bag);B=Counter()
        for j in weights:B[j+h]=a[j]-a[j-1]+B[j-h-1]
        def evaluate(old):
            d=Counter({i:max(0,-B[i]) for i in weights})
            d[0]=max(0 if old else -B[0],0,(s-B[0])//2)
            c={i:B[i]+d[i]-d[i-1]-d[i+1] for i in weights}
            return (min(c.values())>=0 and c[0]+d[0]>=s,sum(d.values()))
        ok,D=evaluate(False)
        assert ok==(mins[0]<=p+1)
        assert mins[2]>=2*(p-1)*(len(bag)//p+D)
        if ok:
            feasible+=1
            W=p+1 if D else p-1
            assert mins==(W,W,2*(p-1)*(len(bag)//p+D),D) and mins in att
        if evaluate(True)!=(ok,D) and ok:oldFails+=1
    print(p,radius,maximum,len(oracle),cases,feasible,oldFails)
if __name__=='__main__':
    print('p radius max_orbits profiles configurations feasible old_errors_on_feasible')
    for arg in [(3,7,5),(5,7,4),(7,8,3),(9,9,2)]:audit(*arg)
