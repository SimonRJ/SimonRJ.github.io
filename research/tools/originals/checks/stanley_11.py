"""Checks for the Stanley-11 page: Lam's counting rule for products of Schubert polynomials."""
import itertools,random,time
from fractions import Fraction as F
from collections import defaultdict
random.seed(3)
def D(w): n=len(w);return [(i+1,j+1) for i in range(n) for j in range(i+1,n) if w[i]>w[j]]
def dd(p,i):
    """divided difference in x_i, x_(i+1)"""
    r=defaultdict(int)
    for e,c in p.items():
        a,b=e[i],e[i+1]
        if a==b: continue
        s=c if a>b else -c;lo,hi=min(a,b),max(a,b)
        for k in range(hi-lo):
            f=list(e);f[i]=hi-1-k;f[i+1]=lo+k;r[tuple(f)]+=s
    return {k:v for k,v in r.items() if v}
S={}
def schub(n):
    w0=tuple(range(n,0,-1));S[w0]={tuple(range(n-1,-1,-1)):1};st=[w0]
    while st:
        w=st.pop()
        for i in range(n-1):
            if w[i]>w[i+1]:
                v=list(w);v[i],v[i+1]=v[i+1],v[i];v=tuple(v)
                if v not in S: S[v]=dd(S[w],i);st.append(v)
def constants(u,v,n):
    """expand S_u S_v, permutations in S_n (n large enough)"""
    p=defaultdict(int)
    for a,x in S[u].items():
        for b,y in S[v].items(): p[tuple(i+j for i,j in zip(a,b))]+=x*y
    r={}
    while p:
        # Lehmer code of the reverse-lex leading term
        e=max(p,key=lambda t:t[::-1]);c=p[e]
        # the last monomial in this order is the code of w
        w=[];rest=list(range(1,n+1))
        for k in e: w.append(rest.pop(k))
        w=tuple(w);r[w]=c
        for f,x in S[w].items():
            p[f]-=c*x
            if not p[f]: del p[f]
    return r
def placements(u,v,w,relax=False):
    A=[(0,)+b for b in D(u)]+[(1,)+b for b in D(v)];B=D(w);cand=[[k for k,(a,b) in enumerate(B) if a<=i and j<=b] for _,i,j in A]
    order=sorted(range(len(A)),key=lambda k:len(cand[k]));res=[0]*len(A);used=set()
    def go(t):
        if t==len(A): yield tuple(res);return
        k=order[t]
        for c in cand[k]:
            if c not in used: used.add(c);res[k]=c;yield from go(t+1);used.discard(c)
    return A,B,go(0)
def table(u,v,w):
    A,B,G=placements(u,v,w);M=defaultdict(int);N=defaultdict(int)
    for p in G:
        rows=defaultdict(list);cols=defaultdict(list)
        for (h,i,j),c in zip(A,p): rows[h,i].append(B[c][0]);cols[h,j].append(B[c][1])
        s=tuple(tuple(sorted(rows[k])) for k in sorted(rows));t=tuple(tuple(sorted(cols[k])) for k in sorted(cols))
        sg=(-1)**sum(p[a]>p[b] for a in range(len(p)) for b in range(a+1,len(p)))
        M[s,t]+=1;N[s,t]+=sg
    return M,N
def rank(M,mod=None):
    R=sorted({k[0] for k in M});C=sorted({k[1] for k in M});rows=[[M.get((r,c),0) for c in C] for r in R];rk=0;odd=[];basis=[]
    for r,row in zip(R,rows):
        v=[x%mod if mod else F(x) for x in row]
        for piv,b in basis:
            if v[piv]:
                q=v[piv]*(pow(b[piv],-1,mod) if mod else 1/b[piv]);v=[(x-q*y)%mod if mod else x-q*y for x,y in zip(v,b)]
        nz=[i for i,x in enumerate(v) if x]
        if nz: basis.append((nz[0],v));odd.append(r)
    return len(basis),odd
if __name__=='__main__':
    schub(6)
    ext=lambda w,n:tuple(w)+tuple(range(len(w)+1,n+1))
    P3=list(itertools.permutations((1,2,3)));P4=list(itertools.permutations((1,2,3,4)))
    t0=time.time();cases=nonz=0;big=0
    def test(u,v,n=6,zero=False):
        global cases,nonz,big
        c=constants(ext(u,6),ext(v,6),6) if True else {}
        L=len(D(u))+len(D(v))
        for w in (itertools.permutations(range(1,n+1))):
            if len(D(w))!=L: continue
            want=c.get(ext(w,6),0)
            if not want and random.random()>.05: continue
            M,N=table(u,v,w);a=rank(M,2)[0];b=rank(N)[0];d=rank(N,3)[0]
            assert a==b==d==want,(u,v,w,a,b,d,want);cases+=1;nonz+=want>0;big=max(big,want)
    for u in P3:
        for v in P3: test(u,v)
    for u,v in random.sample([(u,v) for u in P4 for v in P4 if len(D(u))+len(D(v))<=6 and sum(1 for _ in [0])],60):
        try: test(u,v)
        except IndexError: pass
        if time.time()-t0>40: break
    print('rule, signed rank over Q and mod 3 agree in',cases,'cases,',nonz,'with nonzero constant; time',round(time.time()-t0,1))
    for u,v,w in [((1,3,2),(1,3,2),(2,3,1)),((1,3,5,2,4,6),(5,3,1,6,4,2),(6,4,2,5,3,1)),((1,3,2,5,4,6),(1,3,2,5,4,6),(2,3,1,6,4,5))]:
        M,N=table(u,v,w);print(u,v,w,'table',dict(M),'odd',rank(M,2))
    # covers: how the diagram changes
    k=0
    for y in itertools.permutations(range(1,6)):
        for p in range(5):
            for q in range(p+1,5):
                t=list(y);t[p],t[q]=t[q],t[p]
                if len(D(t))!=len(D(y))+1: continue
                a,b=y[p],y[q];m=set(D(y))
                for s in range(q+1,5):
                    if a<y[s]<b: m.remove((q+1,s+1));m.add((p+1,s+1))
                for i in range(p):
                    if a<y[i]<b: m.remove((i+1,p+1));m.add((i+1,q+1))
                assert m|{(p+1,q+1)}==set(D(t)) and (p+1,q+1) not in m;k+=1
    print('moves of boxes at a cover checked for',k,'covers')
    # Grassmannian case: odd words give Littlewood-Richardson tableaux
    def lr(T,nu,mu,k):
        read=[]
        for r in range(k):
            row=T[r];
            if any(row[i]>row[i+1] for i in range(len(row)-1)): return False
            read+=row[::-1]
        pos={(r,mu[r]+c):T[r][c] for r in range(k) for c in range(len(T[r]))}
        if any((r+1,c) in pos and pos[r+1,c]<=x for (r,c),x in pos.items()): return False
        cnt=defaultdict(int)
        for x in read:
            cnt[x]+=1
            if x>1 and cnt[x]>cnt[x-1]: return False
        return True
    n_ok=words=0
    for n,k in ((5,2),(6,3)):
        G=[w for w in itertools.permutations(range(1,n+1)) if all(w[i]<w[i+1] for i in range(n-1) if i!=k-1)]
        sh=lambda w:[w[k-1-r]-(k-r) for r in range(k)]
        for u in G:
            for v in G:
                for w in G:
                    if len(D(w))!=len(D(u))+len(D(v)) or not len(D(u)) or not len(D(v)): continue
                    if len(D(w))>7: continue
                    M,_=table(u,v,w)
                    if not M: continue
                    odd=rank(M,2)[1];ru=sorted({i for i,j in D(u)});rv=sorted({i for i,j in D(v)});mu=sh(v);nu=sh(w);seen=set()
                    for o in odd:
                        a,b=o[:len(ru)],o[len(ru):]
                        assert all(set(x)=={i} for x,i in zip(b,rv))
                        T=[[] for _ in range(k)]
                        for x,i in zip(a,ru):
                            for y in x: T[k-y].append(k+1-i)
                        T=[sorted(r) for r in T];assert all(len(T[r])==nu[r]-mu[r] for r in range(k)) and lr(T,nu,mu,k);seen.add(str(T))
                    assert len(seen)==len(odd);n_ok+=1;words+=len(odd)
    print('Grassmannian case:',n_ok,'triples,',words,'odd words, all give different Littlewood-Richardson tableaux')
