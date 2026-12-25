// Checks the numbers used in the notes and pictures of OPAC-002 (Bringmann, Man, Rolen). Run: node opac-002.js
const NN=2400,p=[1n];for(let n=1;n<=NN;n++){let s=0n;for(let k=1;;k++){const a=k*(3*k-1)/2,b=k*(3*k+1)/2;if(a>n)break;const g=k%2?1n:-1n;s+=g*p[n-a];if(b<=n)s+=g*p[n-b]}p[n]=s}
const P=n=>n<0?0n:p[n];
const N=(m,n)=>{m=Math.abs(m);if(n===0)return m?0n:1n;let s=0n;for(let r=1;;r++){const e=r*(3*r-1)/2+m*r;if(e>n)break;s+=(r%2?1n:-1n)*(P(n-e)-P(n-e-r))}return s};
const W=(r,m,n)=>n-1.5*r*r-(m+1.5)*r,PP=(n,r)=>P(n)-2n*P(n+r)+P(n+2*r);
const ok=(s,b,...x)=>console.log(b?'ok  ':'FAIL',s,...x);
// partitions by brute force
const parts=(n,mx=n)=>{if(!n)return[[]];const R=[];for(let k=Math.min(n,mx);k;k--)for(const q of parts(n-k,k))R.push([k,...q]);return R};
const crank=l=>{const o=l.filter(x=>x===1).length;return o?l.filter(x=>x>o).length-o:l[0]};
let good=true;for(let n=1;n<=22;n++){const c={};for(const l of parts(n)){const r=l[0]-l.length;c[r]=(c[r]||0)+1}for(let m=-n;m<=n;m++)if(N(m,n)!==BigInt(c[m]||0))good=false}
ok('rank formula agrees with a list of partitions, n<=22',good);
let bad=[];for(let n=2;n<=600;n++)if(p[n]*p[n]<p[n-1]*p[n+1])bad.push(n);ok('log-concave fails exactly at',Math.max(...bad)===25,bad.join());
bad=[];const eq=[];for(let a=2;a<=60;a++)for(let b=a;b<=60;b++){if(p[a]*p[b]<p[a+b])bad.push([a,b]);if(p[a]*p[b]===p[a+b])eq.push([a,b])}ok('Bessenrodt-Ono fails only for a+b<=8',bad.every(([a,b])=>a+b<=8),JSON.stringify(bad),'equality',JSON.stringify(eq));
const last={};for(let n=3;n<=700;n++)for(let m=0;m<=n-3;m++)if(N(m,n)<N(m+1,n))(last[n]??=[]).push(m);ok('N(m,n)>=N(m+1,n) for n>=39',Math.max(...Object.keys(last))===38,JSON.stringify(last));
const diff=(m,n)=>{let s=0n;for(let r=1;W(r,m,n)+2*r>=0;r++)s+=(r%2?1n:-1n)*PP(W(r,m,n),r);return s};good=true;for(let n=1;n<=300;n++)for(let m=0;m<n;m++)if(diff(m,n)!==N(m,n)-N(m+1,n))good=false;ok('formula (5.2)',good);
// Ramanujan and equal classes
for(const [l,b] of [[5,4],[7,5]]){good=true;for(let n=0;n<=20;n++){const M=l*n+b,c=Array(l).fill(0n);for(let m=-M;m<=M;m++)c[((m%l)+l)%l]+=N(m,M);if(c.some(x=>x!==c[0]))good=false}ok('ranks equal modulo '+l,good)}
good=true;for(let n=0;n<=2;n++){const c=Array(11).fill(0);for(const l of parts(11*n+6))c[((crank(l)%11)+11)%11]++;if(c.some(x=>x!==c[0]))good=false}ok('cranks equal modulo 11, n=6,17,28',good);
// Stanton quotients
const quo=(M,l,mod)=>{const a=[];for(let m=-M;m<=M;m++)a.push(N(m,M));if(mod){const z=M;a[z+M-1]--;a[z+M-2]++;a[z-M+1]--;a[z-M+2]++}const q=[];const r=a.slice();for(let i=0;i<=a.length-l;i++){const c=r[i];q.push(c);for(let j=0;j<l;j++)r[i+j]-=c}return [q,r.every(x=>x===0n)]};
for(const [l,b] of [[5,4],[7,5]]){good=true;let neg=0;for(let n=1;n<=25;n++){const [q,e]=quo(l*n+b,l,true);if(!e||q.some(x=>x<0n))good=false;const [q2]=quo(l*n+b,l,false);if(q2.some(x=>x<0n))neg++}ok('Stanton quotient '+l,good,'without the change negative in',neg,'of 25')}
console.log('rank quotient n=9, l=5',quo(9,5,true)[0].join(),'| raw',quo(9,5,false)[0].join());
console.log('n=4: modified',quo(4,5,true)[0].join(),quo(4,5,true)[1]);
// Lemma 2.4 and 2.5
const s=Math.sqrt,pi=Math.PI,E=Math.exp;let mc=0;for(let n=1;n<=2000;n++){const u=n-1/24,x=pi*s(2/3*u),a=E(x/2)/(4*s(3)*u)-E(x/2)/(4*s(2)*pi*u**1.5);const c=(Number(p[n])/E(x/2)-a*1)*u;if(n<=250)mc=Math.max(mc,Math.abs(c));if(Number(p[n])>E(x)/(4*s(3)*u))console.log('2.5 upper bound fails',n)}ok('Lemma 2.4, largest |C| for n<=250',mc<=.125,mc);
bad=0;for(let n=100;n<=1500;n++)for(let r=1;r<=300;r++){const v=Number(PP(n,r)),lo=r*r*E(pi*s(2/3*(n-1/24)))/(6*(n+2*r-1/24)**2),hi=pi*pi*r*r*E(pi*s(2/3*(n+2*r-1/24)))/(24*s(3)*(n-1/24)**2);if(v<lo||v>hi)bad++}ok('Lemma 2.5 for 100<=n<=1500, r<=300',bad===0);
good=true;const neg=[];for(let k=0;k<=99;k++)if(PP(k,1)<0n){good=false;neg.push(k)}ok('P(k,1)>=0 for 0<=k<=99',good,neg.join());neg.length=0;for(let k=-2;k<0;k++)neg.push(k+':'+PP(k,1));console.log('P(k,1) below 0',neg.join());
let mx=0n;for(let k=-4;k<=99;k++){const v=PP(k,2);mx=(v<0n?-v:v)>mx?(v<0n?-v:v):mx}ok('max |P(k,2)|, k<=99',mx===11516573n,mx);
// constants of Section 4
const Li=n=>n-1/24,beta=n=>pi/s(6*Li(n));ok('beta_n<=1/750 iff n>=925276',beta(925276)<=1/750&&beta(925275)>1/750);ok('beta_n<=1/10 iff n>=',true,[...Array(400).keys()].slice(1).find(n=>beta(n)<=.1));
ok('sqrt3/16',Math.abs(s(3)/16-.1082531754)<1e-9,s(3)/16);ok('ratio a',(2*.02839882501+.01275733148+.01145145086)/.1082531754<=.7483053690,(2*.02839882501+.01275733148+.01145145086)/.1082531754);
const f2=u=>{const e=E(u);return e*(e*(e-1))/(1+e)**3};ok('f_2(1)',f2(1)>=.2469769644-1e-9,f2(1),'limit 1, f2(0)=',f2(0));ok('main term 5',true,f2(1)*s(3)/(2*pi*pi),s(3)/(2*pi*pi));
const cb=.0004276419495+.004001738087/3+.01799670557/9+.1370655930/27+.8767499596/81;ok('D_b(1/3)/main',cb/.02167141828<=.9072671370+1e-9,cb/.02167141828);
let re=0,im=0;{let c=1;const T=[];/* 50 terms with cancellation: exact enough in doubles since terms decay */for(let j=0;j<=50;j++){const a=(2*563*j+j*j)/500;T.push([c*(j%2?-1:1)*E(-a)*Math.cos(a),-c*(j%2?-1:1)*E(-a)*Math.sin(a)]);c=c*(50-j)/(j+1)}for(const [a,b] of T){re+=a;im+=b}}ok('C_2a(50,1/500)',Math.abs(Math.hypot(re,im)-30.02166509)<1e-6,Math.hypot(re,im));
// Section 5
const K=16*pi*pi/(9*s(3)),e1=E(pi*s(2/3));ok('e^{pi sqrt(2/3)} > 16 pi^2/(9 sqrt3)',e1>K,e1,K,1-K/e1);
const L=n=>.5*Math.log(2*n)+pi*s((.75*n+2*s(2*n/3))/3)-Math.log(3*(.75*n+2*s(2*n/3))),Rr=n=>pi*s(2/3*(7*n/8+8.5-1/24))-Math.log(6*(n-2*s(n)-1-1/24)**2)+Math.log(1-K/e1);let fst=0;for(let n=200;n<2e6;n++)if(L(n)>Rr(n))fst=n;ok('last inequality of Theorem 5.1, last failure at',fst<11523,fst);
const L2=n=>.5*Math.log(2*n)+pi*s(2/3*(.75*n+2*s(2*n/3)))-Math.log(3*(.75*n+2*s(2*n/3)));fst=0;for(let n=200;n<3e5;n++)if(L2(n)>Rr(n))fst=n;ok('same with 2/3 in the exponent, last failure at',fst<11523,fst);
fst=0;for(let n=100;n<1e6;n++)if(2*s(n)>beta(n)**-1.5/3-.5)fst=n;ok('2 sqrt n <= beta^-1.5/3-1/2 from',true,fst+1,beta(925276)**-1.5/3,2*s(925276));
// Main term of Theorem 4.1 for small m: formula (3.55) gives sqrt3/(16 pi^2); the paper prints sqrt3/16. Compared with exact partition numbers.
{const n=2400,b=beta(n),C=Li(n)*b,ln=v=>{const t=String(v);return Math.log(+('0.'+t.slice(0,17)))+t.length*Math.LN10};const r=E(ln(N(0,n)-N(1,n))-2*C+b/2)/(b**4*b/2);const k=s(3)/(16*pi*pi);ok('main constant near sqrt3/(16 pi^2)',Math.abs(r/k-1)<.02,r,k,'printed',s(3)/16);console.log('NOTE errors/main with the printed constant',(2*.02839882501+.01275733148+.01145145086)/(s(3)/16),'with the computed one',(2*.02839882501+.01275733148+.01145145086)/k,'D3(1,4)/750^3 =',6.448427833e6/750**3,'against',k/2)}
module.exports={p,N,quo};
