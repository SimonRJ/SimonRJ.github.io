"""Checks for the Other-07 page: transversals in Latin squares."""
import itertools as it,random,sys,time
R=random.Random(7)
# ---------- small squares
def reduced(n):
    """all Latin squares of order n with first row and column in order"""
    L=[[None]*n for _ in range(n)];out=[]
    for i in range(n): L[0][i]=i;L[i][0]=i
    row=[set([i]) for i in range(n)];col=[set([i]) for i in range(n)]
    def rec(i,j):
        if i==n: out.append([r[:] for r in L]);return
        if j==n: rec(i+1,1);return
        for s in range(n):
            if s not in row[i] and s not in col[j]:
                L[i][j]=s;row[i].add(s);col[j].add(s);rec(i,j+1);row[i].discard(s);col[j].discard(s)
    if n==1: return [[[0]]]
    rec(1,1);return out
def best(L):
    """largest transversal (only decides between n, n-1 and less) """
    n=len(L)
    def rec(i,cols,syms,skip):
        if i==n: return True
        for j in range(n):
            if not cols>>j&1 and not syms>>L[i][j]&1 and rec(i+1,cols|1<<j,syms|1<<L[i][j],skip): return True
        return skip>0 and rec(i+1,cols,syms,skip-1)
    for k in range(n):
        if rec(0,0,0,k): return n-k
def count(n):
    """full transversals of the addition table of the clock with n hours"""
    def rec(i,c,s): return 1 if i==n else sum(rec(i+1,c|1<<j,s|1<<(i+j)%n) for j in range(n) if not c>>j&1 and not s>>((i+j)%n)&1)
    return rec(0,0,0)
def blow(m,k):
    """k by k clock table, every cell replaced by a random m by m square"""
    base=reduced(m);n=m*k;L=[[0]*n for _ in range(n)]
    for a in range(k):
        for b in range(k):
            Q=R.choice(base);p,q,r=[R.sample(range(m),m) for _ in range(3)]
            for i in range(m):
                for j in range(m): L[a*m+i][b*m+j]=(a+b)%k*m+r[Q[p[i]][q[j]]]
    return L
def shuffle(L):
    n=len(L);p,q,r=[R.sample(range(n),n) for _ in range(3)];return [[r[L[p[i]][q[j]]] for j in range(n)] for i in range(n)]
def mix(n,steps):
    """a random-looking square: start with the clock table and swap symbols along cycles of two rows"""
    L=shuffle([[(i+j)%n for j in range(n)] for i in range(n)])
    for k in range(steps):
        if k and k%(steps//3)==0: L=[list(x) for x in zip(*L)]
        a,b=R.sample(range(n),2);j=j0=R.randrange(n);pos={L[a][x]:x for x in range(n)}
        cyc=[]
        while 1:
            cyc.append(j);j=pos[L[b][j]]
            if j==j0: break
        if len(cyc)<n:
            for j in cyc: L[a][j],L[b][j]=L[b][j],L[a][j]
    return L
def fourth(L,trials):
    """how often do two 3-step walks with equal colours close with equal colours?"""
    n=len(L);col=[[0]*n for _ in range(n)];rowof=[[0]*n for _ in range(n)]
    for i in range(n):
        for j in range(n): col[i][L[i][j]]=j;rowof[j][L[i][j]]=i
    ok=0
    for _ in range(trials):
        c1,c2,c3=R.sample(range(n),3);a,b=R.sample(range(n),2);r=[]
        for x in (a,b):
            y=col[x][c1];z=rowof[y][c2];w=col[z][c3];r.append(L[x][w])
        ok+=r[0]==r[1]
    return ok/trials
class Sq:
    def __init__(s,L):
        s.n=n=len(L);s.L=L;s.c=[[0]*n for _ in range(n)];s.r=[[0]*n for _ in range(n)]
        for i in range(n):
            for j in range(n): s.c[i][L[i][j]]=j;s.r[j][L[i][j]]=i
def rainbow(S,M): return len({S.L[a][b] for a,b in M})==len(M) and len({a for a,b in M})==len(M)==len({b for a,b in M})
def machine(S,gam,boxes,pairs,extra):
    """build the addition machine, feed it `pairs` new pairs of a row and a column and `extra` new colours; returns the numbers"""
    n=S.n;c0=0;ident={}   # row -> column of c0 edges in the stock
    rows=list(range(n));R.shuffle(rows);stock=rows[:int(gam*n)];free=set(rows[int(gam*n):]) # c0 edges by row
    ID={a:S.c[a][c0] for a in stock};cols=[c for c in range(1,n)];R.shuffle(cols);C0=cols[:boxes];rest=set(cols[boxes:])
    par=lambda b:S.r[b][c0]  # partner row of a column
    BOX={}
    for d in C0:   # a box: a d-link and a bridge between the partners of its ends
        while 1:
            x=R.randrange(n);y=S.c[x][d];x2=S.c[x][c0];y2=par(y)     # x row,y column; x2 column,y2 row
            w1=R.randrange(n);w2=R.randrange(n)                       # two more c0 edges by rows
            es=[x,y2,w1,w2]
            if len(set(es))<4 or not set(es)<=free: continue
            F=[(x,y),(y2,S.c[w1][c0]),(w1,S.c[w2][c0]),(w2,x2)]
            cs=[S.L[a][b] for a,b in F]
            if len(set(cs))==4 and set(cs[1:])<=rest and rainbow(S,F):
                BOX[d]=([(a,S.c[a][c0]) for a in es],F);free-=set(es);rest-=set(cs[1:]);break
    RB=[e for d in C0 for e in BOX[d][1]];Cadd={S.L[a][b] for a,b in RB};size0=len(ID);live=set(C0)
    fr=sorted(free);A=R.sample(fr,pairs);B=[]
    while len(B)<pairs:
        b=R.randrange(n)
        if par(b) in free and b not in B: B.append(b)
    new=set(R.sample(sorted(rest),extra));missing=set(new);hist=[]
    def cover(x,y,avoid=()):
        """bridge x - w1=w2 - w3=w4 - y through two stock edges and three box colours"""
        nonlocal RB
        for w1 in [S.c[x][d] for d in live]:
            a1=par(w1)
            if a1 not in ID or a1 in avoid: continue
            for d3 in live:
                a2=S.r[y][d3]
                if a2 not in ID or a2==a1 or a2 in avoid: continue
                F=[(x,w1),(a1,ID[a2]),(a2,y)];cs={S.L[a][b] for a,b in F}
                if len(cs)==3 and cs<=live:
                    del ID[a1],ID[a2]
                    for d in cs:
                        for e in BOX[d][0]: ID[e[0]]=e[1]
                        RB=[e for e in RB if e not in BOX[d][1]];missing.update(S.L[a][b] for a,b in BOX[d][1])
                        live.discard(d)
                    RB+=F;missing.difference_update(cs);return
        raise SystemExit('no bridge found, square too small')
    def chain(k):
        """k missing colours in a row through k+1 stock edges; returns the two people left over"""
        nonlocal RB
        def go(path,used):
            if len(used)==k: return path,used
            for d in missing-set(used):
                b=S.c[path[-1]][d];a=par(b)      # leave the row end, arrive at a column, cross to its partner row
                if a in ID and a not in path:
                    r=go(path+[a],used+[d])
                    if r: return r
        for s in list(ID):
            r=go([s],[])
            if r: break
        path,used=r;F=[(path[i],ID[path[i+1]]) for i in range(k)];x=path[-1];y=ID[path[0]]
        for a in path: del ID[a]
        RB+=F;missing.difference_update(used);return x,y
    for x,y in zip(A,B): cover(x,y)
    hist.append(len(missing))
    while len(missing)>10:
        x,y=chain(10);cover(x,y);hist.append(len(missing))
    x,y=chain(len(missing)-1)
    # final check
    rowsall=sorted(list(ID)+[a for a,b in RB]+[x]);colsall=sorted(list(ID.values())+[b for a,b in RB]+[y])
    va=sorted(stock+[a for d in C0 for a,b in BOX[d][0]]+A);vb=sorted([S.c[a][c0] for a in stock+[a for d in C0 for a,b in BOX[d][0]]]+B)
    assert rowsall==va and colsall==vb and rainbow(S,RB) and len(missing)==1
    assert {S.L[a][b] for a,b in RB}|missing==Cadd|new and all(S.L[a][b]==c0 for a,b in ID.items())
    return dict(stock=size0,after=len(ID),links=len(RB),colours=len(Cadd)+extra,hist=hist)
def match(adj,right):
    m={}
    def aug(x,seen):
        for y in adj[x]:
            if y in right and y not in seen:
                seen.add(y)
                if y not in m or aug(m[y],seen): m[y]=x;return True
        return False
    return all(aug(x,set()) for x in range(len(adj))) and m
def ok(adj,h):
    Y=set(range(2*h//3));Z=range(2*h//3,4*h//3)
    return all(match(adj,Y|set(q)) for q in it.combinations(Z,h//3))

def build(n,adj,seed=1):
    # a link row a - column b has colour a+b (mod n); identity colour 0
    h=len(adj);ny=2*h//3;S=R.sample(range(n),2*ny)  # c0 links as rows a, column -a
    useR=set(S);useC={-a%n for a in S};cols={0};P=[]
    def newrow(cond=lambda a:True):
        while 1:
            a=R.randrange(n)
            if a not in useR and cond(a): return a
    def switcher(r1,c1,r2,c2):
        """two disjoint links with the same colour: 4 people, 3 colours, covers either link's ends"""
        while 1:
            d,e=R.sample(range(1,n),2)
            # r1-w1 colour d, x1-c1 colour e ; r2-w2 colour d, x2-c2 colour e ; w is a column, x is a row
            w1,w2=(d-r1)%n,(d-r2)%n;x1,x2=(e-c1)%n,(e-c2)%n;f=(x1+w1)%n
            assert f==(x2+w2)%n
            if len({d,e,f})<3 or {d,e,f}&cols or {w1,w2}&useC or {x1,x2}&useR or w1==w2 or x1==x2: continue
            cols.update({d,e,f});useC.update({w1,w2});useR.update({x1,x2})
            # cover link 1: r1w1, x1c1, x2w2 ; cover link 2: r2w2, x2c2, x1w1
            return ([x1,x2],[w1,w2],[d,e,f],[(r1,w1),(x1,c1),(x2,w2)],[(r2,w2),(x2,c2),(x1,w1)])
    G=[]
    for x in range(h):
        E=[S[y] for y in adj[x]]
        while 1:
            d,e=R.sample(range(1,n),2);f=(d+e)%n
            # each link a,-a gets a partner link: column d-a, row e+a, colour d+e
            wc=[(d-a)%n for a in E];xr=[(e+a)%n for a in E];u=R.randrange(n);v=(f-u)%n
            if f==0 or {d,e,f}&cols or set(wc+[v])&useC or set(xr+[u])&useR or len(set(wc+[v]))<len(E)+1 or len(set(xr+[u]))<len(E)+1: continue
            break
        cols.update({d,e});useC.update(wc+[v]);useR.update(xr+[u]);cols.add(f)
        sw=[switcher(xr[i],wc[i],u,v) for i in range(len(E))]
        G.append((E,d,e,u,v,wc,xr,sw))
    Vr=[a for g in G for a in [g[3]]+g[6]+[q for s in g[7] for q in s[0]]]+S[:ny]
    Vc=[b for g in G for b in [g[4]]+g[5]+[q for s in g[7] for q in s[1]]]+[-a%n for a in S[:ny]]
    C=[c for g in G for c in [g[1],g[2]]+[q for s in g[7] for q in s[2]]]
    return S,G,Vr,Vc,C
def absorb(n,adj,S,G,choice):
    m=match(adj,set(range(len(S)//2))|set(choice));M=[]
    for y,x in m.items():
        E,d,e,u,v,wc,xr,sw=G[x];i=adj[x].index(y);a=E[i];M+=[(a,wc[i]),(xr[i],-a%n)]
        for j,s in enumerate(sw): M+=s[4] if j==i else s[3]     # turn switcher i to cover u,v and the others to cover their own partner link
    return M
def small():
    t=time.time()
    for n in range(1,7):
        S=reduced(n);b=[best(L) for L in S];print(n,'squares',len(S),{v:b.count(v) for v in sorted(set(b))},flush=True)
    print('clock tables',[count(n) for n in range(1,10)],round(time.time()-t,1))
    print('blow-ups of the 2-hour clock by 3 and 5:',{best(blow(3,2)) for _ in range(60)},{best(blow(5,2)) for _ in range(3)},round(time.time()-t,1))
    n=60;print('fourth edge equal: clock',fourth(shuffle([[(i+j)%n for j in range(n)] for i in range(n)]),20000),' mixed',fourth(mix(n,4000),20000),' blow-up 3x20',fourth(blow(3,20),20000))
def machines():
    t=time.time();n=1000
    for name,L in (('clock',shuffle([[(i+j)%n for j in range(n)] for i in range(n)])),('mixed',mix(n,3000))):
        S=Sq(L);print(name,round(time.time()-t,1));print(machine(S,.5,70,2,1),round(time.time()-t,1),flush=True)
def absorber():
    t=time.time();n=601
    adj=[[3, 6], [2, 7], [0, 2, 6], [0, 5], [1, 3, 7], [1, 4]];h=len(adj);S,G,Vr,Vc,C=build(n,adj);assert len(set(C))==len(C)
    bad=0;N=0
    for q in it.combinations(range(2*h//3,4*h//3),h//3):
        M=absorb(n,adj,S,G,q);N+=1
        good=sorted(a for a,b in M)==sorted(Vr+[S[y] for y in q]) and sorted(b for a,b in M)==sorted(Vc+[-S[y]%n for y in q]) and sorted((a+b)%n for a,b in M)==sorted(C);bad+=not good
    print('people',len(Vr)+len(Vc),'colours',len(C),'choices',N,'failures',bad,round(time.time()-t,2))
if __name__=='__main__': small();machines();absorber()
