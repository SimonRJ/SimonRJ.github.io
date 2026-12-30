// Checks for other-12 (Rudin's conjecture from abc). Run: node research/tools/originals/checks/other-12.js
// Every step of Sections 2 to 6 is tested on real progressions that have five pairs of squares with the same index sum.
'use strict';
let bad=0,cnt={};const ok=(c,s)=>{if(!c){console.log('FAIL '+s);bad++}else cnt[s]=(cnt[s]||0)+1};
const B=BigInt,abs=x=>x<0n?-x:x,isq=x=>{if(x<0n)return -1n;let r=B(Math.floor(Math.sqrt(Number(x))));while(r*r>x)r--;while((r+1n)*(r+1n)<=x)r++;return r};
const gcdB=(a,b)=>{a=abs(a);b=abs(b);while(b){[a,b]=[b,a%b]}return a};
const rnd=(x,n)=>{let q=x/n,r=x-q*n;if(2n*r>n)q++;else if(2n*r< -n)q--;return q};
const gdiv=(a,b)=>{const n=b[0]*b[0]+b[1]*b[1];return[rnd(a[0]*b[0]+a[1]*b[1],n),rnd(a[1]*b[0]-a[0]*b[1],n)]},gmul=(a,b)=>[a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0]],gsub=(a,b)=>[a[0]-b[0],a[1]-b[1]];
const ggcd=(a,b)=>{while(b[0]||b[1]){const r=gsub(a,gmul(gdiv(a,b),b));a=b;b=r}return a},nrm=a=>a[0]*a[0]+a[1]*a[1];
const divides=(a,b)=>{const q=gdiv(b,a);const r=gsub(b,gmul(q,a));return !r[0]&&!r[1]};
const vp=(x,p)=>{x=abs(x);let v=0;if(!x)return 99;while(x%p===0n){x/=p;v++}return v};
const vpi=(z,pi)=>{let v=0;while(divides(pi,z)){z=gdiv(z,pi);v++}return v};
const factor=n=>{const f=[];for(let p=2n;p*p<=n;p++)if(n%p===0n){let e=0;while(n%p===0n){n/=p;e++}f.push([p,e])}if(n>1n)f.push([n,1]);return f};
const piOf=p=>{for(let r=2n;r<p;r++)if((r*r+1n)%p===0n)return ggcd([p,0n],[r,1n])};
const log=x=>Math.log(Number(x));
let cases=0,splits22=0;
function test(a,q,N,t,R){ // R: five pairs [n_small,n_big]
  const S=2n*a+q*t;let Z=R.map(([m,n])=>{const x=isq(a+q*n),y=isq(a+q*m);return{x,y,d:n-m}});
  Z.sort((u,v)=>(u.d>v.d?-1:1));
  Z.forEach(z=>{ok(z.x*z.x+z.y*z.y===S&&z.x>z.y&&z.y>0n,'S = x^2 + y^2 = 2a + qt with x > y > 0');ok(z.d>=1n&&z.d<B(N),'1 <= d <= N - 1');ok((z.d-t)%2n===0n,'d = t mod 2');z.A=q*z.d;z.Bv=2n*z.x*z.y;ok(z.A*z.A+z.Bv*z.Bv===S*S,'a_i^2 + b_i^2 = S^2')});
  ok(new Set(Z.map(z=>z.d)).size===5,'the five d are different');
  const P={};
  for(let i=0;i<5;i++)for(let j=i+1;j<5;j++){const u=Z[i],v=Z[j],D=u.A*v.Bv-u.Bv*v.A,E=u.A*v.Bv+u.Bv*v.A;ok(D>0n&&E>0n,'D and E are positive');
    const g=ggcd([u.x,u.y],[v.x,v.y]),Kp=nrm(g),K=S/Kp;ok(Kp*K===S,'K K\' = S');const uu=gdiv([u.x,u.y],g),vv=gdiv([v.x,v.y],g);ok(nrm(uu)===K,'K = |u|^2');ok(nrm(ggcd(uu,vv))===1n,'u and v coprime');
    const ub=[uu[0],-uu[1]];ok([[1n,0n],[-1n,0n],[0n,1n],[0n,-1n]].some(e=>{const w=gmul(e,ub);return w[0]===vv[0]&&w[1]===vv[1]}),'v is a unit times the conjugate of u');
    ok(D%(q*Kp*Kp)===0n&&E%(q*K*K)===0n,'J- and J+ are whole numbers');const Jm=D/(q*Kp*Kp),Jp=E/(q*K*K);
    ok(Jm*Jp===u.d*u.d-v.d*v.d&&Jm>=1n&&Jp>=1n&&Jm<=B(N)*B(N)&&Jp<=B(N)*B(N),'J- J+ = d_i^2 - d_j^2, 1 <= J <= N^2');
    ok(D*E===q*q*S*S*(u.d*u.d-v.d*v.d),'D E = q^2 S^2 (d_i^2 - d_j^2)');ok(D<=q*B(N)*S,'D <= qNS');
    ok(Kp*Kp<=B(N)*S&&K*K*B(N)>=S,'(K\')^2 <= NS and K >= sqrt(S/N)');
    if(q%2n===0n)ok(vp(S,2n)===1&&vp(Kp,2n)===1&&vp(K,2n)===0,'q even: v2(S) = v2(K\') = 1, v2(K) = 0');
    P[i+','+j]={D,Kp,K,Jm}}
  const F=factor(S),split=F.filter(([p])=>p%4n===1n);ok(gcdB(q,S)===gcdB(q,2n),'gcd(q,S) = gcd(q,2)');
  const lab={};
  for(const [p,e] of split){const pi=piOf(p),al=Z.map(z=>vpi([z.x,z.y],pi)),pib=[pi[0],-pi[1]];
    Z.forEach((z,i)=>{ok(vpi([z.x,z.y],pib)===e-al[i],'v at the conjugate prime is e - alpha');const b=2*al[i]>e?1:0;lab[p+'_'+i]=b;ok(2*Math.abs(al[i]-e*b)<=vp(z.d,p),'|alpha - e beta| <= v_p(d)/2')});
    for(let i=0;i<5;i++)for(let j=i+1;j<5;j++)ok(vp(P[i+','+j].Kp,p)===e-Math.abs(al[i]-al[j]),'v_p(K\') = e - |alpha_i - alpha_j|')}
  for(const [p] of F.filter(([p])=>p%4n!==1n))for(let i=0;i<5;i++)for(let j=i+1;j<5;j++)ok(vp(P[i+','+j].K,p)===0,'inert primes and 2 do not divide K');
  let Tq=0;const quads=[[0,1,2,3],[0,1,2,4],[0,1,3,4],[0,2,3,4],[1,2,3,4]];let sumLogP=0;
  for(const Q of quads){const k=(a,b)=>P[Q[a]+','+Q[b]],pr=[[[0,1],[2,3]],[[0,3],[1,2]],[[0,2],[1,3]]];
    ok(k(0,1).D*k(2,3).D+k(0,3).D*k(1,2).D===k(0,2).D*k(1,3).D,'Pluecker relation');
    const X=pr.map(([u,v])=>k(...u).Kp*k(...v).Kp),A=pr.map(([u,v])=>k(...u).Jm*k(...v).Jm);
    ok(A[0]*X[0]**2n+A[1]*X[1]**2n===A[2]*X[2]**2n&&A.every(x=>x>=1n&&x<=B(N)**4n),'A1 X1^2 + A2 X2^2 = A3 X3^2 with A <= N^4');
    const PP=[1n,1n,1n];for(const [p,e] of split){const b=Q.map(i=>lab[p+'_'+i]);if(b.filter(x=>x).length===2){splits22++;const nu=pr.findIndex(([u,v])=>b[u[0]]===b[u[1]]);PP[nu]*=p**B(e)}}
    ok(gcdB(PP[0],PP[1])===1n&&gcdB(PP[0],PP[2])===1n&&gcdB(PP[1],PP[2])===1n,'the P are pairwise coprime');
    const H=gcdB(gcdB(X[0],X[1]),X[2]),D0=Q.reduce((s,i)=>s*Z[i].d,1n);ok(D0<=B(N)**4n,'D0 <= N^4');
    const tn=X.map((x,i)=>{const num=x/H,den=PP[i]*PP[i],g=gcdB(num,den);return[num/g,den/g]});
    ok(tn.every(([n,d])=>D0%n===0n&&D0%d===0n),'numerator and denominator of t divide D0');
    const c=tn.map(([n,d],i)=>A[i]*(D0*n/d)**2n);ok(tn.every(([n,d])=>(D0*n)%d===0n),'D0 t is whole');
    ok(c[0]*PP[0]**4n+c[1]*PP[1]**4n===c[2]*PP[2]**4n&&c.every(x=>x>=1n&&x<=B(N)**20n),'c1 P1^4 + c2 P2^4 = c3 P3^4 with c <= N^20');
    const G=gcdB(gcdB(c[0]*PP[0]**4n,c[1]*PP[1]**4n),c[2]*PP[2]**4n);ok((c[0]*c[1]*c[2])%G===0n,'the gcd of the terms divides c1 c2 c3');
    PP.forEach(x=>sumLogP+=log(x))}
  let sep=0,tot=0,T=0;const wt=split.map(([p,e])=>e*log(p));
  for(let i=0;i<5;i++)for(let j=i+1;j<5;j++){let w=0;split.forEach(([p],h)=>{if(lab[p+'_'+i]!==lab[p+'_'+j])w+=wt[h]});ok(Math.abs(w-log(P[i+','+j].K))<=(log(Z[i].d)+log(Z[j].d))/2+1e-9,'separation weight close to log K');sep+=w}
  split.forEach(([p],h)=>{tot+=wt[h];const s=[0,1,2,3,4].filter(i=>lab[p+'_'+i]).length;if(s===2||s===3)T+=wt[h]});
  const lS=log(S),lN=Math.log(N);ok(sep>=5*lS-15*lN-1e-9,'sum of the ten separation weights >= 5 log S - 15 log N');ok(tot<=lS+1e-9&&5*lS-15*lN<=4*lS+2*T+1e-9,'inequality (10)');ok(T<=sumLogP+1e-9,'T <= sum of log P over all quadruples');
  cases++}
// progressions with many squares
const runs=[[1n,24n,20000],[1n,120n,20000],[1n,5n,20000],[1n,7n,20000],[2n,7n,20000],[1n,40n,20000],[1n,168n,20000],[9n,40n,20000],[3n,11n,20000],[1n,3n,20000]];
for(const [a,q,N] of runs){const idx=[];for(let n=0;n<N;n++){const v=a+q*B(n);const r=isq(v);if(r*r===v&&v>0n)idx.push(B(n))}
  const by={};for(let i=0;i<idx.length;i++)for(let j=0;j<i;j++){const t=idx[i]+idx[j];(by[t]||(by[t]=[])).push([idx[j],idx[i]])}
  let done=0;for(const t of Object.keys(by)){const R=by[t];if(R.length>=5&&done<60){for(let s=0;s+5<=R.length&&done<60;s+=5){test(a,q,N,B(t),R.slice(s,s+5));done++}}}
  console.log(`a=${a}, q=${q}, N=${N}: ${idx.length} squares, ${done} groups of five pairs tested`)}
console.log(cases+' groups tested, '+splits22+' balanced splits seen');for(const [k,v] of Object.entries(cnt))console.log('ok   '+k+' ('+v+')');
// pigeonhole and Section 6
{let g=true;for(let N=1;N<2e5;N++){const m=Math.floor(5*Math.sqrt(N))+1;if(!(m*(m-1)/2>=m*m/3&&m*m/3>4*(2*N-1)))g=false}console.log((g?'ok   ':'FAIL ')+'m > 5 sqrt N gives C(m,2) >= m^2/3 > 4(2N-1), N < 200000');if(!g)bad++}
{let g=true;const w=q=>{let k=0,x=q;for(let p=2;p*p<=x;p++)if(x%p===0){k++;while(x%p===0)x/=p}return k+(x>1)};
 for(let q=2;q<=1500;q++){const cap=(q%8===0?4:q%4===0?2:1)*2**(w(q)-(q%2===0?1:0));for(let a=1;a<q;a++){if(gcdB(B(a),B(q))!==1n)continue;let c=0;for(let x=0;x<q;x++)if((x*x-a)%q===0)c++;if(c>cap){g=false}}}
 console.log((g?'ok   ':'FAIL ')+'x^2 = a mod q has at most 2 roots per odd prime power and 4 for the power of 2, q <= 1500');if(!g)bad++}
{const Qc=(N,q,a)=>{let c=0;for(let n=0;n<N;n++){const r=Math.round(Math.sqrt(a+q*n));if(r*r===a+q*n)c++}return c};console.log('squares among N terms of 1, 25, 49, ... and of 1, 2, 3, ...: '+[6,10,20,50,100,1000].map(N=>N+': '+Qc(N,24,1)+' vs '+Qc(N,1,1)).join(', '))}
console.log(bad?bad+' FAILED':'all passed');
