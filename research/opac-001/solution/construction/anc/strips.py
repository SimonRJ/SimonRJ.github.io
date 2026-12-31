"""Single-input strip extension. Run the signed Lean build first for the fallback."""
from functools import cache
from pathlib import Path
import os, subprocess, ast
from collections import Counter
def J(x):
    return tuple(sum(a>=i for a in x) for i in range(1,x[0]+1))
def block(a,b,p):
    L=a+b+1
    side=L//(2*p)*p
    if a<side:return a//p*p
    if b<side:return L-(b//p+1)*p
    if L%2 and L-2*side>=p and abs(a-b)<p:return (L-p)//2
    return None
def strip(x,p,step=1):
    d=sum(t>=i for i,t in enumerate(x,1))
    A=Counter(J(x)[d:])
    B=Counter(x[d:])
    for i in range(1,d+1):
        j=block(A[i],B[i],p)
        if j is None:continue
        t=j+(A[i]-j+step*((p+1)//2))%p-A[i]
        A[i]+=t;B[i]-=t
        return tuple(d+sum(A[k] for k in range(r,d+1)) for r in range(1,d+1))+tuple(k for k in range(d,0,-1) for _ in range(B[k])),i
    return None
@cache
def signed(x,p,back):
    wd=Path(__file__).resolve().parent/'signed'
    cmd=['lean','-s262144','--run','One.lean',str(p),'back' if back else 'adj',*map(str,x)]
    return tuple(ast.literal_eval(subprocess.check_output(cmd,cwd=wd,env=dict(os.environ,LEAN_PATH=str(wd)),text=True)))
def hybrid(x,p,step=1,wire=signed):
    assert p in (5,7) and x and x[-1]>0 and tuple(sorted(x,reverse=True))==x and sum(x)%p==(p+3)//2
    def short(r):return (r+p//2)%p-p//2
    def path(y,r,back):
        if r<0:return J(path(J(y),-r,back))
        for _ in range(r):
            y=wire(y,p,back)
            while (hit:=strip(y,p,1 if back else -1)) is not None:
                y=wire(hit[0],p,back)
        return y
    hit=strip(x,p,step)
    if hit:return hit[0]
    r=short(x[0]-len(x))
    return path(path(x,r,True),short(r+step),False)
if __name__=='__main__':
    import sys
    p,*x=map(int,sys.argv[1:])
    print(hybrid(tuple(x),p))
