"""Second check for at most 7 vertices. Needs python-sat and:
    g++ -O2 -std=c++17 -pthread second_enumeration.cpp -o en; for n in 4 5 6 7; do ./en $n > p$n.txt; done; python3 second_check.py
Each line of p7.txt is a pair (D, L), as bit sets of faces; the complex is D together with the cone over L. Every k is tested."""
import higher_k as H, collections, itertools
from multiprocessing import Pool
def work(a):
    n,z=a; m=n-1; c=collections.Counter(); bad=[]
    fs=[frozenset(i for i in range(m) if f>>i&1) for f in range(1<<m)]
    seen=set()
    for i,l in enumerate(open('p%d.txt'%n)):
        if i%4!=z: continue
        D,L=(int(x,16) for x in l.split())
        S={fs[f] for f in range(1<<m) if D>>f&1}|{fs[f]|{m} for f in range(1<<m) if L>>f&1}
        if i%200==0 or n<7: assert H.kfold(S,2)
        for k in range(2,n+1):
            if k>2 and not H.kfold(S,k): break
            r=H.split(S,k); c[n,k,r]+=1
            if not r: bad.append((k,l))
    return c,bad
if __name__=='__main__':
    c=collections.Counter(); b=[]
    with Pool(4) as p:
        for x,y in p.imap_unordered(work,[(n,z) for n in (4,5,6,7) for z in range(4)]): c+=x; b+=y
    print(sorted(c.items())); print('failures',b)
