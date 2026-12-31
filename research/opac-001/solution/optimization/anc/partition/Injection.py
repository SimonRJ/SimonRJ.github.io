"""Executable version of the injection of the large-size lemma. Input d stores multiplicities d[1:] with d[0]=0."""
from math import isqrt
from random import Random


def target(n, p):
    assert n >= 16000 and p in (5, 7) and n % p == p//2 + 2
    m = n//2 + (p//2 - n//2) % p
    return n - 1 - m


def encode(n, p, d):
    ell = len(d)-1
    assert d[0]==0 and min(d)>=0 and n==ell**2 + 2*sum(i*x for i,x in enumerate(d))
    if ell >= 13:
        top = 2*ell+2
        a = ell+1
        out = [i for i in range(2,ell+1) for _ in range(d[i])]
    else:
        j = max(range(1,ell+1), key=lambda i:i*d[i])
        top = 51 + 2*(ell*(ell-1)//2+j-1)
        a = 26
        out = []
        for i in range(1,ell+1):
            if i != j:
                q,b = divmod(d[i],2)
                out.extend([2*i]*q+[2*i+1]*b)
    out.extend([top,top])
    t = target(n,p)
    copies, extra = divmod(t-sum(out),a)
    assert copies >= 1
    out.extend([a]*(copies-1)+[a+extra])
    out.sort(reverse=True)
    assert out[0]==out[1]==top and out[-1]>=2 and sum(out)==t
    return out


def decode(n, out):
    top = out[0]
    if top % 2 == 0:
        ell = (top-2)//2
        j = 1
        d = [0]*(ell+1)
        for x in out:
            if x<=ell:
                d[x]+=1
    else:
        z = (top-51)//2
        ell = (isqrt(8*z+1)+1)//2
        j = z-ell*(ell-1)//2+1
        d = [0]*(ell+1)
        for x in out:
            if x<26:
                d[x//2]+=2-x%2
    u = (n-ell*ell)//2
    d[j],rem = divmod(u-sum(i*x for i,x in enumerate(d)),j)
    assert rem == 0
    return d


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Use Python without -O.")
    rng = Random(20261221)
    tests = 0
    for p in (5,7):
        for ell in range(1,128):
            n = max(16000,ell*ell)
            while n%p!=p//2+2 or (n-ell*ell)%2:
                n+=1
            u = (n-ell*ell)//2
            for k in range(1,ell+1) if ell<=13 else (1,ell):
                d = [0]*(ell+1)
                d[k] = u//k
                d[1] += u%k
                assert decode(n,encode(n,p,d))==d
                tests += 1
            for _ in range(6):
                d = [0]*(ell+1)
                balance = u
                while balance:
                    i = rng.randint(1,min(ell,balance))
                    count = rng.randint(1,balance//i)
                    balance -= count*i
                    d[i]+=count
                assert decode(n,encode(n,p,d))==d
                tests += 1
    print(tests, "sample encode/decode checks passed. See the large-size lemma for the general proof.")
