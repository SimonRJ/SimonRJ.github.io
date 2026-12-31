"""The two Python evaluators share every step except the per-key path/index codec.
sigma reads the rounded index of x and decodes it with the ordered codec, using the same key
and orientation as Action.step. Test R.step(x,b) = sigma^-1(O.step(sigma(x),b)) on all inputs,
and that sigma preserves the weight and commutes with the reflection.
Usage: python3 relabel.py DIR_OF_optimal.py [p]"""
import sys; sys.path.insert(0, sys.argv[1])
from optimal import Action, encode, decode, flip, transpose
def parts(n,b):
    if not n: yield (); return
    for i in range(1,min(n,b)+1):
        for t in parts(n-i,i): yield (i,)+t
def address(T,x):
    """Key, orientation and path exactly as in the first lines of Action.step."""
    t=T.t; n=t.n
    swap=t.mod and not t.rank and n<T.p
    if swap and x in ((n,),(1,)*n): x=transpose(x)
    path=encode(x,t.rank); a,c=path[0]; w=a-c if t.rank else c-a
    if t.mod and abs(w)==n-int(t.rank): w=(1 if w>0 else -1)*(n-(2 if t.rank else t.p))*(-1 if swap else 1)
    rev=w<0 or (w==0 and path>flip(path))
    k=abs(w) if w else (0 if path==flip(path) else -1)
    return w,k,rev,(flip(path) if rev else path),swap
def sigma(O,R,x):
    t=O.t; w,k,rev,q,swap=address(R,x)
    q=O.route(k,index=R.route(k,q))
    y=decode(flip(q) if rev else q,t.rank,t.n)
    return transpose(y) if swap and y in ((t.n,),(1,)*t.n) else y
only=[int(a) for a in sys.argv[2:]]
bad=tot=moved=0; first=None
for p,r in [(5,4),(7,5),(11,6)]:
    if only and p not in only: continue
    for m in range(5 if p==5 else 4 if p==7 else 3):
        n=p*m+r
        for kind in (('rank','modified-rank') if p<11 else ())+('crank','modified-crank'):
            O=Action(n,p,kind,rounded=False); R=Action(n,p,kind,rounded=True)
            X=list(parts(n,n))
            s={x:sigma(O,R,x) for x in X}; si={y:x for x,y in s.items()}
            assert set(si)==set(X)
            I=transpose if O.t.rank else (lambda x:decode(flip(encode(x,False)),False,n))
            for x in X:
                assert address(O,x)[0]==address(O,s[x])[0] and s[I(x)]==I(s[x])
                moved+=s[x]!=x
                for b in (1,-1):
                    tot+=1
                    if R.step(x,b)!=si[O.step(s[x],b)]:
                        bad+=1; first=first or (kind,p,n,x,b)
print('p',only or 'all','directional outputs',tot,'relabelling failures',bad,'objects moved by sigma',moved,'first failure',first)
