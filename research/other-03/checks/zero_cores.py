# For n <= N: checks that for a t-core lambda (t=4,5) the row of lambda is zero on every class with a
# part divisible by t (count from rowfrac dumps >= number of such classes), and that a 4-core exists.
import sys
def partitions(n, m=None):
    if m is None: m = n
    if n == 0: yield (); return
    for k in range(min(n, m), 0, -1):
        for r in partitions(n-k, k): yield (k,) + r
def show(p):
    out=[]; i=0
    while i < len(p):
        j=i
        while j < len(p) and p[j]==p[i]: j+=1
        out.append(str(p[i]) + (f"^{j-i}" if j-i>1 else "")); i=j
    return " ".join(out) if out else "empty"
def hooks(p):
    conj=[sum(1 for x in p if x>j) for j in range(p[0])] if p else []
    return [p[i]-j-1 + conj[j]-i-1 + 1 for i in range(len(p)) for j in range(p[i])]
def is_core(p,t): return all(h % t for h in hooks(p))
rows, N = sys.argv[1], int(sys.argv[2])
print("n\tp(n)\tmaxzero\tmaxzero%\tpart div by 4 %\t4-core used\tits zeros\tok")
for n in range(1, N+1):
    data = {}
    for line in open(f"{rows}/rows_{n}.tsv"):
        s,a,b=line.split("\t"); data[s]=(int(a),int(b))
    P=list(partitions(n)); p=len(P)
    div4=sum(1 for m in P if any(x%4==0 for x in m))
    core=next((l for l in P if is_core(l,4)), None)
    mz=max(z for _,z in data.values())
    ok = core is not None and data[show(core)][1] >= div4
    print(f"{n}\t{p}\t{mz}\t{100*mz/p:.1f}\t{100*div4/p:.1f}\t{show(core) if core else '-'}\t{data[show(core)][1] if core else '-'}\t{ok}")
