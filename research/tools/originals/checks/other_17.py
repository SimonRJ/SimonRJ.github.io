"""Checks for the Other-17 page: Ramsey numbers. Run: python3 other_17.py ; with python-sat installed it also tests Lemmas 7 and 8 (about a minute)."""
import collections,itertools as it,random,sys,time
def clique(adj,S,k):
    if k==0: return True
    while S:
        v=S.bit_length()-1;S&=~(1<<v)
        if clique(adj,S&adj[v],k-1): return True
    return False
def refine(n,adj,c):
    while 1:
        k=[(c[v],tuple(sorted(c[u] for u in range(n) if adj[v]>>u&1))) for v in range(n)]
        m={x:i for i,x in enumerate(sorted(set(k)))};d=[m[x] for x in k]
        if len(m)==len(set(c)): return d
        c=d
def canon(n,adj):
    best=None
    def rec(c):
        nonlocal best
        c=refine(n,adj,c);cl=collections.defaultdict(list)
        for v in range(n): cl[c[v]].append(v)
        big=[k for k in sorted(cl) if len(cl[k])>1]
        if not big:
            o=sorted(range(n),key=lambda v:c[v]);code=0
            for i in range(n):
                for j in range(i): code=code<<1|(adj[o[i]]>>o[j]&1)
            best=code if best is None else min(best,code);return
        for v in cl[big[0]]:
            e=[2*x for x in c];e[v]-=1;rec(e)
    rec([0]*n);return best
def gen(s,t,N):
    """all graphs without s friends and t strangers, 1..N people"""
    ALL=[[[0]]]
    for n in range(1,N):
        seen={};full=(1<<n)-1
        for a in ALL[-1]:
            co=[full&~a[v]&~(1<<v) for v in range(n)]
            for S in range(1<<n):
                if clique(a,S,s-1) or clique(co,full&~S,t-1): continue
                b=[a[v]|((S>>v&1)<<n) for v in range(n)]+[S];seen.setdefault(canon(n+1,b),b)
        ALL.append(list(seen.values()))
    return ALL
def identity():
    for _ in range(300):
        n=random.randint(3,14);p=random.random();A=[[0]*n for _ in range(n)]
        for i,j in it.combinations(range(n),2): A[i][j]=A[j][i]=int(random.random()<p)
        e=lambda S:sum(A[x][y] for x,y in it.combinations(S,2));s=0
        for v in range(n):
            P=[u for u in range(n) if A[v][u]];M=[u for u in range(n) if u!=v and not A[v][u]];s+=2*(e(M)-e(P))-len(P)*(n-2*len(P))
        assert s==0
def circle(n,S,s,t):
    a=[sum(1<<u for u in range(n) if min((u-v)%n,(v-u)%n) in S) for v in range(n)];f=(1<<n)-1;b=[f&~a[v]&~(1<<v) for v in range(n)]
    return not clique(a,f,s) and not clique(b,f,t)
def arithmetic():
    """Steps 4 and 5 of Proposition 6"""
    def kinds(a):
        for m in range(5):
            for s in range(0,a-5*m+1):
                if a>=21 and m>2: continue
                if a>=23 and not (a==23 and s==13 if m==2 else s>=a-21): continue
                yield m,s
    return sum(a+b>=46+max(s-M,0)+max(S-m,0) for a in range(23,70) for b in range(a+1) for m,s in kinds(a) for M,S in kinds(b))
def contributions():
    top={24:126,23:118,22:112,21:106}
    return {d:(45-d)*(44-d)//2-top[45-d]-top[d]-d*(46-2*d)//2 for d in top}
def sat():
    from pysat.solvers import Solver
    from pysat.card import ITotalizer
    R35=gen(3,5,12)
    def base(n,s,t):
        ed={p:i+1 for i,p in enumerate(it.combinations(range(n),2))};E=lambda a,b:ed[min(a,b),max(a,b)];C=[];top=len(ed);le={}
        for q in it.combinations(range(n),s): C.append([-ed[p] for p in it.combinations(q,2)])
        for q in it.combinations(range(n),t): C.append([ed[p] for p in it.combinations(q,2)])
        for v in range(n):
            T=ITotalizer(lits=[E(v,u) for u in range(n) if u!=v],ubound=8,top_id=top);top=T.top_id;C+=T.cnf.clauses+[[-T.rhs[7]]]
            Z=ITotalizer(lits=[-E(v,u) for u in range(n) if u!=v],ubound=n-1,top_id=top);top=Z.top_id;C+=Z.cnf.clauses
            le[v]={d:Z.rhs[n-2-d] for d in range(2,8)}   # true whenever v has at most d friends
        return ed,E,C,le
    # Lemma 7: smallest degree d of vertex 0; d<=2 leaves 14 strangers without 3 strangers and 5 friends, impossible
    ed,E,C,le=base(17,5,4)
    for d in (3,4,5,6):   # all degrees 7 is impossible, 17*7 is odd
        S=Solver(name='cadical153' if d<6 else 'glucose4',bootstrap_with=C+[[E(0,u)*(1 if u<=d else -1)] for u in range(1,17)]+[[-le[v][d-1]] for v in range(1,17)])
        if d<6: assert not S.solve();continue
        K=gen(4,4,6)[5]
        for a in R35[9]:
            asm=[(-1 if a[x]>>y&1 else 1)*ed[7+x,7+y] for x,y in it.combinations(range(10),2)];reg=all(bin(x).count('1')==4 for x in a)
            if min(bin(x).count('1') for x in a)<2: continue
            for k in (K if reg else [None]): assert not S.solve(assumptions=asm+([] if k is None else [(1 if k[x]>>y&1 else -1)*ed[1+x,1+y] for x,y in it.combinations(range(6),2)]))
    print('Lemma 7 confirmed',flush=True)
    # Lemma 8: by Lemma 7 the two strangers have exactly 4 friends; their common strangers form a group of 11 or 12 people
    ed,E,C,le=base(21,5,5);C+=[[-le[v][3]] for v in range(21)]
    for strict in (0,1):
        S=Solver(name='glucose4',bootstrap_with=C);yes=no=0
        if strict:
            for q in it.combinations(range(21),4):
                cl=[-ed[p] for p in it.combinations(q,2)]
                for x in it.product(range(4),repeat=4):
                    if sum(x)==4: S.add_clause(cl+[-le[v][7-y] for v,y in zip(q,x) if y])
        for w in (11,12):
            c=w-11;N0=range(2,6);N1=range(6-c,10-c);W=range(10-c,21)
            for a in R35[w-1]:
                asm=[-E(0,1)]+[E(0,u)*(1 if u in N0 else -1) for u in range(2,21)]+[E(1,u)*(1 if u in N1 else -1) for u in range(2,21)]+[(-1 if a[x]>>y&1 else 1)*E(W[x],W[y]) for x,y in it.combinations(range(w),2)]
                if S.solve(assumptions=asm): yes+=1
                else: no+=1
        print('Lemma 8,','with' if strict else 'without','the condition on four friends: solutions in',yes,'of',yes+no,'cases',flush=True)
if __name__=='__main__':
    t=time.time();identity();print('equation of Section 3 holds')
    for l in gen(4,5,8):
        h=sorted(collections.Counter(sum(bin(x).count('1') for x in a)//2 for a in l).items());print(len(l),'graphs, links',h[0],'to',h[-1])
    print('R(3,5) lists',[len(x) for x in gen(3,5,13)])
    print('circles',circle(5,[1],3,3),circle(8,[1,4],3,4),circle(17,[1,2,4,8],4,4),circle(41,[2,3,4,6,7,9,10,11,15,16],5,5))
    print('least contributions',contributions(),'combinations left in Steps 4 and 5:',arithmetic(),round(time.time()-t,1),'s')
    try: sat()
    except ImportError: print('python-sat is not installed, so Lemmas 7 and 8 were not tested')
    print(round(time.time()-t,1),'s')
