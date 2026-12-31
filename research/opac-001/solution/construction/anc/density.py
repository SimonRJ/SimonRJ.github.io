from math import isqrt
def counts(N,p):
    partitions=[1]+[0]*N
    for i in range(1,N+1):
        for j in range(i,N+1):partitions[j]+=partitions[j-i]
    residual=[0]*(N+1)
    f=[1]+[0]*N
    for i in range(1,isqrt(N)+1):
        n=N-i*i
        g=[0]*(n+1)
        for j in range(2*p):
            r=(j+1)%(2*p)
            if r%2 and r>=p:r-=p
            if r:
                for a in range(i*j,n+1):g[a]+=r*f[a-i*j]
        for a in range(i*2*p,n+1):g[a]+=g[a-i*2*p]
        for a in range(n+1):residual[i*i+a]+=g[a]
        f=g
    return partitions,residual
if __name__=='__main__':
    print('p n total residual direct_percentage')
    for p in (5,7):
        a,b=counts(5000,p)
        for k in [0,1,2,3,4,10,50,100,300,700]:
            n=p*k+(p+3)//2
            print(p,n,a[n],b[n],f'{100*(a[n]-b[n])/a[n]:.10f}')
