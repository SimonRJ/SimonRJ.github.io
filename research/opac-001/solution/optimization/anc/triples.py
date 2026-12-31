"""Sharp reflected cycles for binary words with three ones. Python 3.10+."""
from itertools import combinations
from math import comb
def rev(x):return tuple(-a for a in reversed(x))
class Triples:
    def __init__(self,p):
        assert p>=5 and p%2 and p%3
        self.p=p; self.h=p//2; self.m=(p+1)//6
    def copies(self,i):
        n=self.p-4-abs(i)
        b=sum((n-3*j)%2==0 for j in range(n//3+1))
        return b+self.m*((i==0)-(abs(i)==1))
    def blocks(self,w,fixed):
        h=self.h
        if fixed:
            yield (0,False),self.copies(0)
            yield (0,True),self.m
            return
        for i in range(w-h,w+h+1):
            if w or i>0:yield (i,False),self.copies(i)
        if w and (w<h or w==h+1):yield (0,True),self.m
    def rows(self,w,fixed):
        h=self.h
        for a in range(-h,h-1):
            lo=max(a+1,w-a-h)
            hi=min(h-1,(w-a-1)//2)
            if w==0:
                if fixed:lo=max(lo,0);hi=min(hi,0)
                else:lo=max(lo,1)
            if hi>=lo:yield a,lo,hi-lo+1
    def step(self,x,k=1):
        h,p=self.h,self.p
        assert len(x)==3 and -h<=x[0]<x[1]<x[2]<=h
        w=sum(x); fixed=x==rev(x)
        neg=w<0 or (not w and x[1]<0)
        if neg:x=rev(x);w=-w
        pos=0
        for a,l,c in self.rows(w,fixed):
            if a==x[0]:pos+=x[1]-l;break
            pos+=c
        else:raise ValueError
        for (i,b),c in self.blocks(w,fixed):
            if pos<c:break
            pos-=c
        else:raise ValueError
        if neg:i=-i;w=-w
        w=i+(w+k-i+h)%p-h
        if b and abs(w)==h:w=w-p if w>0 else w+p
        fixed=w==0 and i==0
        neg=w<0 or (not w and i<0)
        if neg:w=-w;i=-i
        for key,c in self.blocks(w,fixed):
            if key==(i,b):break
            pos+=c
        else:raise ValueError
        for a,l,c in self.rows(w,fixed):
            if pos<c:
                y=(a,l+pos,w-a-l-pos)
                return rev(y) if neg else y
            pos-=c
        raise ValueError
def audit(p):
    T=Triples(p);h=T.h
    F={x:T.step(x) for x in combinations(range(-h,h+1),3)}
    assert set(F)==set(F.values())
    for x,y in F.items():
        assert (sum(y)-sum(x))%p==1 and F[rev(y)]==rev(x) and T.step(y,-1)==x
    unseen=set(F); W=jump=tv=e=0
    while unseen:
        x=y=next(iter(unseen));weights=[]
        for j in range(p):
            unseen.remove(y);weights.append(sum(y))
            g=abs(sum(F[y])-sum(y));jump=max(jump,g);tv+=g;y=F[y]
        width=max(weights)-min(weights);W=max(W,width);e+=width>p-1
        assert x==y
    assert W==jump==p+1 and tv==2*(p-1)*(comb(p,3)//p+T.m) and e==T.m
    print(p,len(F),W,jump,tv,e)
if __name__=='__main__':
    print('length words spread jump variation exceptions')
    for p in range(5,66,2):
        if p%3:audit(p)
