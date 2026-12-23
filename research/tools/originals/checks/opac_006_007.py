"""Check the statements on the OPAC-006 and OPAC-007 pages (Klivans and Liscio) by playing the games."""
import random, sys
from itertools import combinations
from collections import Counter, defaultdict
random.seed(6)
def play(labels, take, left, right, start=None, rng=random):
    """Random game. take chips are chosen at a site, the smallest go left, the largest go right. Returns the final place of each chip and the move list."""
    pos=defaultdict(list); log=[]
    for i,l in enumerate(labels): pos[start[i] if start else 0].append((l,i))
    while True:
        s=[k for k,v in pos.items() if len(v)>=take]
        if not s: return pos,log
        k=rng.choice(s); before=len(pos[k]); c=sorted(rng.sample(pos[k],take))
        for x in c: pos[k].remove(x)
        mid=c[left:take-right]
        pos[k-1]+=c[:left]; pos[k+1]+=c[take-right:]; pos[k]+=mid
        log.append((k,before,[x[1] for x in c]))
def loops(m): return sorted([-m,0,m]+[s*j for j in range(1,m) for s in (1,-1) for _ in (0,1)])
def groups(m,r): return sorted(j for j in list(range(-m,0))+list(range(1,m+1)) for _ in range(r))
def grid(log,m,full):
    """The last m-|k| moves at site k use every chip there, and follow the grid order."""
    f=Counter(k for k,_,_ in log); seen=Counter(); time={}
    for t,(k,b,_) in enumerate(log):
        seen[k]+=1; j=f[k]-seen[k]          # j moves at k are still to come
        x,y=(j+k,j) if k>=0 else (j,j-k)
        time[x,y]=t
        if x<m and y<m: assert b==full,(k,b)
    for (x,y),t in time.items():
        if x<m and y<m:
            for q in ((x+1,y),(x,y+1)):
                if q in time: assert time[q]<t
    return f,time
def rearranged(labels,log,m,take,left,right):
    """Play all moves outside the diamond first and return the picture just before the diamond starts."""
    f=Counter(k for k,_,_ in log); seen=Counter(); pos=[0]*len(labels); order=[[],[]]
    for k,_,c in log:
        seen[k]+=1; order[f[k]-seen[k]<m-abs(k)].append((k,c))
    for k,c in order[0]:
        assert all(pos[i]==k for i in c)
        for i in c[:left]: pos[i]-=1
        for i in c[take-right:]: pos[i]+=1
    snap=pos[:]
    for k,c in order[1]:
        assert sorted(i for i in range(len(pos)) if pos[i]==k)==sorted(c)
        for i in c[:left]: pos[i]-=1
        for i in c[take-right:]: pos[i]+=1
    return snap,pos
if __name__=='__main__':
    for m in range(1,8):
        for _ in range(400 if m<6 else 60):
            L=loops(m); end,log=play(L,3,1,1); f,_t=grid(log,m,3)
            assert all(l==k for k,v in end.items() for l,_ in v)
            assert all(f[k]==(m-abs(k))**2 for k in range(-m,m+1))
            snap,fin=rearranged(L,log,m,3,1,1); assert all(p==l for p,l in zip(fin,L))
            c=Counter(snap); assert c=={k:3 if k==0 else 2 for k in range(-m+1,m)}
            for a in range(1,m+1):
                z=[p for p,l in zip(snap,L) if l<a-m]; assert len(z)==2*a-1
                for l in range(a): assert sum(p>l for p in z)<=a-l-1
                assert sum(p<a-m for p in z)>=a-1
            q=snap[:]                       # Lemma 11: the home score after each sweep
            for sw in range(m):
                for k in range(sw,sw-m,-1):
                    t=sorted(i for i in range(len(q)) if q[i]==k); assert len(t)==3; q[t[0]]-=1; q[t[2]]+=1
                for a in range(1,m+1):
                    if sw<a: assert sum(q[i]<a-m for i in range(2*a-1))>=a+sw
            assert q==fin
    print('OPAC-006: random games with 3, 7, ..., 27 chips all end sorted; firing counts, grid, diamond picture, crowd bounds and home scores hold')
    for r in (1,2,3):
        for m in range(1,7):
            for _ in range(200):
                L=groups(m,r); end,log=play(L,2*r,r,r); f,_t=grid(log,m,2*r)
                assert all(l==k for k,v in end.items() for l,_ in v)
                assert all(f[k]==(m-abs(k))*(m-abs(k)+1)//2 for k in range(-m,m+1))
                snap,fin=rearranged(L,log,m,2*r,r,r); assert Counter(snap)=={k:2*r if k==0 else r for k in range(-m+1,m)}
    print('OPAC-007: random games with r=1,2,3 and up to 36 chips all end sorted')
    # Theorem 3.1 of the paper: the chips finish one site left of what is printed
    for n in range(1,6):
        L=[*range(-n,0),*range(1,n+2)]; S=[-1]*n+[0]*(n+1); shifts=set()
        for _ in range(200):
            end,_l=play(L,2,1,1,S); shifts|={k-l for k,v in end.items() for l,_ in v}
        print('Theorem 3.1, n =',n,'final site minus label:',shifts)
    # games that do not sort
    def ends(n,take,side,labels):
        start=((0,)*n); seen={start}; todo=[start]; out=set()
        while todo:
            p=todo.pop(); at=defaultdict(list)
            for i,k in enumerate(p): at[k].append(i)
            moved=False
            for k,v in at.items():
                if len(v)<take: continue
                moved=True
                for c in combinations(v,take):
                    q=list(p)
                    for i in c[:side]: q[i]-=1
                    for i in c[take-side:]: q[i]+=1
                    q=tuple(q)
                    if q not in seen: seen.add(q); todo.append(q)
            if not moved: out.add(p)
        return len(out),len(seen)
    print('all games, 3-chip rule, (endings, positions):',{n:ends(n,3,1,None) for n in (3,4,5,6,7,8,9)})
    print('all games, 4-chip rule:',{n:ends(n,4,2,None) for n in (4,5,6,7,8)})
    print('all games, 2-chip rule:',{n:ends(n,2,1,None) for n in (2,3,4,5,6,7,8)})
    # Lemma 3.10 of the paper says twins cannot both sit on certain extreme sites. Eleven chips are enough to break that.
    m=3; L=loops(m); found=None
    for trial in range(20000):
        pos={i:0 for i in range(len(L))}; log=[]
        while found is None:
            at=defaultdict(list)
            for i,k in pos.items(): at[k].append(i)
            s=[k for k,v in at.items() if len(v)>2]
            if not s: break
            k=random.choice(s); c=sorted(random.sample(at[k],3)); pos[c[0]]-=1; pos[c[2]]+=1; log.append((k,[L[i] for i in c]))
            for lab in (1,2):
                tw=[pos[i] for i in range(len(L)) if L[i]==lab]
                if (lab+m)%2==0 and tw.count((lab-m)//2)==2 or (m-lab)%2==0 and tw.count((lab+m)//2)==2: found=(lab,tw,log[:])
        if found: break
    print('Lemma 3.10 twin rule broken with 11 chips:',found)
