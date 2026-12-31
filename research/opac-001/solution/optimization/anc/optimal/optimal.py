"""Python 3.10+. Exact single-input maps. No partition enumeration in Action."""
from functools import cache
from collections import Counter,defaultdict

def transpose(x):
    return tuple(sum(t>=i for t in x) for i in range(1,max(x,default=0)+1))

def encode(x,rank):
    y=transpose(x)
    if rank:
        return tuple((a-i,b-i) for i,(a,b) in enumerate(zip(x,y),1) if a>=i)
    u=x.count(1)
    if u==0:
        v=x[0]; A=(); B=x[1:]
    else:
        v=sum(t>u for t in x)
        A=x[v:len(x)-u]
        B=transpose(tuple(t-u-1 for t in x[:v]))
    return ((u,v),)+tuple((A.count(i),B.count(i)) for i in range(max(u,v),1,-1))

def decode(path,rank,n):
    if rank:
        d=len(path)
        return tuple(i+a for i,(a,b) in enumerate(path,1))+transpose(tuple(i+b-d for i,(a,b) in enumerate(path,1)))
    u,v=path[0]
    def parts(j):
        return tuple(i for i,t in zip(range(max(u,v),1,-1),path[1:]) for _ in range(t[j]))
    A,B=parts(0),parts(1)
    e=n-u*v-u-v-sum(A+B)
    if u==0:return (v,)+B+(1,)*e
    if v==0:return A+(1,)*u
    D=transpose(B+(1,)*e)
    return tuple(u+1+t for t in D+(0,)*(v-len(D)))+A+(1,)*u

def flip(path):return tuple((b,a) for a,b in path)

class Trees:
    # keys are positive integers, 0 (fixed), or -1 (one representative per free zero pair)
    def __init__(self,n,p,kind):
        assert n>=2 and kind in ('rank','crank','modified-rank','modified-crank')
        self.n=n; self.p=p; self.rank=kind.split('-')[-1]=='rank'
        self.mod=kind.startswith('modified')
        self.count=cache(self._count)
        self.roots=defaultdict(list)
        for a in range(n+1):
            for b in range(n+1):
                if self.rank:
                    r=n-a-b-1
                    if r<0 or a<b:continue
                    w=a-b
                    if self.mod and w==n-1:w=n-2
                    state=(r,a,b)
                else:
                    u,v=a,b
                    if v<u or (u==0 and v<2):continue
                    r=n-u*v-u-v
                    if r<0:continue
                    w=v-u
                    if self.mod and w==n:w=abs(n-p)
                    if self.mod and n==p:raise ValueError("requires n != p for modified crank")
                    state=(r,u,v,v)
                for key in ([w] if w else [0,-1]):
                    self.roots[key].append(((a,b),(key if key<=0 else 1,state)))
    def terminal(self,node):
        mode,t=node
        return (t[0]==0 if self.rank else t[3]<2 and (t[1]>0 or t[0]==0)) and mode!=-1
    def branches(self,node):
        mode,t=node
        if self.rank:
            r,a,b=t
            choices=(((i,j),(r-i-j-1,i,j)) for i in range(min(r,a)) for j in range(min(r-i,b)))
        else:
            r,u,v,k=t
            if k<2:return
            choices=(((i,j),(r-k*(i+j),u,v,k-1)) for i in range(r//k+1 if k<=u else 1)
                     for j in range((r-k*i)//k+1))
        for (i,j),state in choices:
            if mode==0 and i!=j or mode==-1 and i>j:continue
            yield (i,j),(1 if i!=j else mode,state)
    def _count(self,node):
        if self.terminal(node):return 1
        return sum(self.count(t) for _,t in self.branches(node))
    def size(self,key):return sum(self.count(t) for _,t in self.roots[key])
    def route(self,key,path=None,index=0):
        # Ordered prefix blocks. Encode returns index, decode returns path.
        options=self.roots[key]; out=[]
        while True:
            for symbol,node in options:
                if path is not None:
                    if symbol==path[len(out)]:break
                    index+=self.count(node)
                elif index<self.count(node):break
                else:index-=self.count(node)
            else:raise ValueError("invalid path/index")
            out.append(symbol)
            if self.terminal(node):
                if path is None:return tuple(out)
                assert len(path)==len(out)
                return index
            options=self.branches(node)

    def rounded(self,key,path=None,index=0):
        """Match a prefix tree to a balanced binary interval tree, Section 16.
        Multiway nodes are split by bisecting their ordered child lists."""
        def fork(group):
            mid=len(group)//2
            return group[:mid],group[mid:]
        def mass(group):return sum(self.count(t) for _,t in group)
        def expand(group):
            while len(group)==1:
                symbol,node=group[0]
                out.append(symbol)
                if self.terminal(node):return []
                group=list(self.branches(node))
            return group
        def refine(col,steps,j,y):
            new=[y]
            for i,bit in enumerate(steps):
                m=col[i]; product=col[i+1]*new[-1]
                new.append((product+(m-1 if bit!=j else 0))//m if m else 0)
            return new
        out=[]; group=expand(self.roots[key])
        size=self.size(key); col=[size]; steps=[]
        lo=0; hi=size
        if path is not None:
            while group:
                left,right=fork(group)
                bit=int(all(sym!=path[len(out)] for sym,_ in left))
                group=right if bit else left
                steps.append(bit);col.append(mass(group))
                group=expand(group)
            while hi-lo>1:
                mid=(hi+lo)//2
                trial=refine(col,steps,0,mid-lo)
                if trial[-1]:hi=mid;col=trial
                else:col=refine(col,steps,1,hi-mid);lo=mid
            return lo
        while hi-lo>1:
            mid=(hi+lo)//2
            steps.append(int(index>=mid))
            if index>=mid:lo=mid
            else:hi=mid
            col.append(hi-lo)
        while group:
            left,right=fork(group)
            trial=refine(col,steps,0,mass(left))
            if trial[-1]:group=left;col=trial
            else:col=refine(col,steps,1,mass(right));group=right
            group=expand(group)
        return tuple(out)

class Action:
    def __init__(self,n,p,kind='rank',rounded=True,centre_order=False):
        """rounded: two-tree rounding (True) or prefix ranks (False) inside each fibre.
        centre_order: list the interval blocks by centre, as the Lean evaluator does,
        and not all unbent blocks before all bent ones. Every choice gives an action with
        the same weights along its orbits up to relabelling (anc/alignment/Variants.lean)."""
        assert p>=3 and p%2
        self.t=t=Trees(n,p,kind); self.p=p; h=p//2
        self.route=t.rounded if rounded else t.route
        self.s=s=t.size(0); a=Counter({0:s+2*t.size(-1)})
        for i in range(1,n+1):a[i]=a[-i]=t.size(i)
        self.a=a
        # A = (sum_{-h}^h z^i) B
        B=Counter()
        for i in range(-n,n+1):B[i+h]=a[i]-a[i-1]+B[i+h-p]
        if any(B[i] for i in range(n-h+1,n+h+1)):raise ValueError("unequal residues")
        D=Counter({i:max(0,-B[i]) for i in range(-n,n+1)})
        D[0]=max(0,-B[0],(s-B[0]+1)//2)
        C=Counter({i:B[i]+D[i]-D[i-1]-D[i+1] for i in range(-n-1,n+2)})
        self.B,self.D,self.C=B,D,C
        self.blocks=defaultdict(list)
        self.shapes={}
        if min(C.values())<0 or C[0]+D[0]<s:
            if sum(a.values())!=p:raise ValueError("spread p+1 infeasible")
            shapes=[((0,2),1,tuple(i for i in sorted(a) if a[i]))]
        else:
            shapes=[((i,j),m,tuple(range(i-h,i+h+1)) if j==0 else
                    (i-h-1,)+tuple(range(i-h+1,i+h))+(i+h+1,))
                    for j,T in enumerate((C,D)) for i,m in sorted(T.items()) if m]
        if centre_order:shapes.sort(key=lambda t:t[0])
        fixed=s; odd=sum(m%2 for (i,j),m,_ in shapes if i==0)
        self.f={}
        for key,m,W in shapes:
            i,j=key
            self.shapes[key]={w%p:w for w in W}
            assert len(self.shapes[key])==p
            for w in W:
                if w>0:self.blocks[w].append((key,m))
            if 0 in W and i>0:self.blocks[-1].append((key,m))
            if i==0:
                assert 0 in W
                f=m%2+min(m-m%2,fixed-odd)
                assert f>=0
                fixed-=f; odd-=m%2
                self.f[key]=f
                self.blocks[0].append((key,f))
                self.blocks[-1].append((key,(m-f)//2))
        assert fixed==0
        for w in range(-1,n+1):assert sum(m for _,m in self.blocks[w])==t.size(w)
    def mirror(self,key,l):
        i,j=key
        if i:return (-i,j),l
        f=self.f[key]
        return key,l if l<f else f+((l-f)^1)
    def step(self,x,b=1):
        t=self.t; n=t.n
        assert sum(x)==n and tuple(sorted(x,reverse=True))==x and min(x)>0
        swap=t.mod and not t.rank and n<self.p
        if swap and x in ((n,),(1,)*n):x=transpose(x)
        path=encode(x,t.rank)
        a,c=path[0]; w=a-c if t.rank else c-a
        if t.mod and abs(w)==n-int(t.rank):w=(1 if w>0 else -1)*(n-(2 if t.rank else t.p)) * (-1 if swap else 1)
        rev=w<0 or (w==0 and path>flip(path))
        k=abs(w) if w else (0 if path==flip(path) else -1)
        l=self.route(k,flip(path) if rev else path)
        for key,m in self.blocks[k]:
            if l<m:break
            l-=m
        else:raise AssertionError
        if k==-1 and key[0]==0:l=self.f[key]+2*l
        if rev:key,l=self.mirror(key,l)
        w=self.shapes[key][(w+b)%self.p]
        rev=w<0 or (w==0 and (key[0]<0 or (key[0]==0 and l>=self.f[key] and (l-self.f[key])%2)))
        if rev:key,l=self.mirror(key,l)
        k=abs(w)
        if not w and (key[0] or l>=self.f[key]):
            k=-1
            if not key[0]:l=(l-self.f[key])//2
        for K,m in self.blocks[k]:
            if K==key:break
            l+=m
        else:raise AssertionError
        path=self.route(k,index=l)
        y=decode(flip(path) if rev else path,t.rank,n)
        return transpose(y) if swap and y in ((n,),(1,)*n) else y
