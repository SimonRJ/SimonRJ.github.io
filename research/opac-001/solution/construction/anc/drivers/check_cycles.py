"""Independent small examples, using the native Lean CLI with no wire cache."""
import subprocess, concurrent.futures
def parts(n,m):
    if n==0: yield ();return
    for a in range(min(n,m),0,-1):
        for t in parts(n-a,a): yield (a,)+t
def flip(x): return tuple(sum(a>=i for a in x) for i in range(1,x[0]+1))
def run(t):
    p,mode,x=t
    import json
    return tuple(json.loads(subprocess.check_output(['./runCycle',str(p),mode,*map(str,x)])))
with concurrent.futures.ThreadPoolExecutor(3) as pool:
    for p,n in [(5,4),(7,5),(5,9)]:
        xs=list(parts(n,n))
        jobs=[(p,m,x) for m in ['next','prev'] for x in xs]
        out=dict(zip(jobs,pool.map(run,jobs)))
        f=lambda x: out[p,'next',x]
        b=lambda x: out[p,'prev',x]
        r=lambda x: (x[0]-len(x))%p
        for x in xs:
            y=f(x)
            assert y in xs and (r(y)-r(x))%p==1 and b(y)==x and f(b(x))==x and f(flip(y))==flip(x)
            orbit=[x]
            for i in range(p):orbit.append(f(orbit[-1]))
            assert orbit[-1]==x and len(set(orbit))==p
            print(p,x,'=>',y,'inverse',b(x),flush=True)
        print('PASS',p,n,len(xs),flush=True)
