// Checks for other-11 (no three in line). Run: node research/tools/originals/checks/other-11.js
'use strict';
let bad=0;const ok=(c,s)=>{console.log((c?'ok   ':'FAIL ')+s);if(!c)bad++};
const gcd=(a,b)=>b?gcd(b,a%b):a,B3=x=>x*(x-1)*(x-2)/6;
const src=require('fs').readFileSync(__dirname+'/../../../../assets/papers/other-11-viz.js','utf8'),seeds=JSON.parse(src.match(/const seeds=(\{.*?\});/)[1]);
// Table 1
const orb=(n,[x,y])=>{const p=[[x,y],[y,n-1-x],[n-1-x,n-1-y],[n-1-y,x]];return n%2&&x===y?[p[0],p[2]]:p};
for(const n of Object.keys(seeds).map(Number)){const P=seeds[n].flatMap(p=>orb(n,p));let good=new Set(P.map(String)).size===2*n;for(let i=0;i<P.length&&good;i++){const D=new Set();for(let j=0;j<P.length;j++)if(j!==i){let a=P[j][0]-P[i][0],b=P[j][1]-P[i][1];const g=gcd(Math.abs(a),Math.abs(b));a/=g;b/=g;if(a<0||a===0&&b<0){a=-a;b=-b}const k=a+','+b;if(D.has(k)){good=false;break}D.add(k)}}ok(good,`Table 1, n=${n}: ${P.length} points, no three in line`)}
// number of collinear triples
const tn=n=>{let s=0;for(let a=1;a<n;a++)for(let b=1;b<n;b++)s+=(n-a)*(n-b)*gcd(a,b);return 2*s-n*n*(n*n-1)/6};
const brute=n=>{const P=[];for(let i=0;i<n;i++)for(let j=0;j<n;j++)P.push([i,j]);let c=0;for(let a=0;a<P.length;a++)for(let b=0;b<a;b++)for(let d=0;d<b;d++)if((P[a][0]-P[d][0])*(P[b][1]-P[d][1])===(P[a][1]-P[d][1])*(P[b][0]-P[d][0]))c++;return c};
ok([3,4,5,6,7,8].every(n=>tn(n)===brute(n)),'formula for t_n, n=3..8: '+[3,4,5,6,7,8].map(tn));
const lb=(N,k)=>{let s=0;for(let a=1;a<=k;a++)s+=Math.log((N-a+1)/a);return s},logC=(n,k)=>{const q=tn(n)/B3(n*n);return lb(n*n,k)+B3(k)*Math.log1p(-q)};
let first=0,last=0;for(let n=3;n<=560;n++){if(logC(n,2*n)<0){if(!first)first=n}else last=n}ok(first===493&&last===492,'C(n,2n) below one from n='+first+' on (tested to 560); log10 at 60: '+(logC(60,120)/Math.LN10).toFixed(2));
{const o=[];for(const n of [4,10,20,40,60]){const N=n*n/2,q=tn(n)/B3(n*n);o.push(n+': '+((lb(N,n)+B3(2*n)*Math.log1p(-q))/Math.LN10).toFixed(1))}console.log('half-turn symmetry, simplest version, log10 of the count:',o.join('  '))}
ok(Math.abs(Math.PI/Math.sqrt(3)-1.8138)<1e-4,'pi/sqrt3 = 1.8138; coefficient at 2: '+(2-24/Math.PI**2).toFixed(4));
// lines with at least three points
const lines=n=>{let c=0;const add=(a,b)=>{ // direction (a,b), b may be negative: count lines with >=3 points
 const A=a,Bb=Math.abs(b);const f=k=>Math.max(0,n-k*A)*Math.max(0,n-k*Bb);c+=f(2)-f(3)-0;for(let k=3;;k++){break}return 0};
 for(let a=0;a<n;a++)for(let b=0;b<n;b++){if(gcd(a,b)!==1)continue;const f=k=>Math.max(0,n-k*a)*Math.max(0,n-k*b);const L=f(2)-f(3);c+=(a&&b?2:1)*L}return c};
// starts of segments with exactly k further points: f(k)-f(k+1) counts lines with >= k+1 points
const T2={56:[3136,784,415230,103868],57:[3249,812,446296,118241],58:[3364,841,476358,119160],59:[3481,870,510756,135183],60:[3600,900,546354,136660]};
for(const n of [56,57,58,59,60]){const L=lines(n);ok(T2[n][0]===n*n&&T2[n][1]===(n%2?(n*n-1)/4:n*n/4)&&L===T2[n][2],`n=${n}: ${n*n} variables, ${T2[n][1]} reduced, ${L} lines with at least three points`)}
console.log('ratio to n^4 at 60:',(lines(60)/60**4).toFixed(5),' limit',(5/12/Math.PI**2).toFixed(5),' share of pairs',(5/6/Math.PI**2).toFixed(4));
// reduced constraints: distinct vectors with more than two free places
for(const n of [56,57,58,59,60]){const m=n>>1,H=n%2?[(n+1)/2,(n-1)/2]:[m,m],id=new Map();for(let i=0;i<H[0];i++)for(let j=0;j<H[1];j++)for(const p of orb(n,[i,j]))id.set(p[0]*n+p[1],i*n+j);
 const S=new Set();for(let a=0;a<n;a++)for(let b=-n+1;b<n;b++){if(a===0&&b!==1||a>0&&gcd(a,Math.abs(b))!==1)continue;if(a===1&&b===0)continue;for(let x=0;x<n;x++)for(let y=0;y<n;y++){const px=x-a,py=y-b;if(px>=0&&py>=0&&py<n)continue;let u=x,v=y,l=[];while(u<n&&v>=0&&v<n){const h=id.get(u*n+v);if(h!==undefined)l.push(h);u+=a;v+=b}if(l.length<3)continue;S.add(l.sort((p,q)=>p-q).join())}}
 for(let y=0;y<n;y++){const l=[];for(let x=0;x<n;x++){const h=id.get(x*n+y);if(h!==undefined)l.push(h)}S.delete(l.sort((p,q)=>p-q).join())}
 const extra=n%2?(n+1)/2:0;ok(S.size+n+extra===T2[n][3],`n=${n}: ${S.size} different reduced line rules + ${n} row rules`+(extra?` + ${extra} column rules that repeat rows`:"")+` = ${S.size+n+extra}`)}
// counting all solutions on small boards
const count=n=>{let c=0;const P=[],free=(x,y)=>{for(let i=0;i<P.length;i++)for(let j=0;j<i;j++)if((P[i][0]-x)*(P[j][1]-y)===(P[i][1]-y)*(P[j][0]-x))return false;return true},go=r=>{if(r===n){c++;return}for(let a=0;a<n;a++){if(!free(a,r))continue;P.push([a,r]);for(let b=a+1;b<n;b++)if(free(b,r)){P.push([b,r]);go(r+1);P.pop()}P.pop()}};go(0);return c};
const cs=[2,3,4,5,6,7].map(count);ok(cs.join()==='1,2,11,32,50,132','solutions with 2n points for n=2..7: '+cs);
// modular hyperbolas
ok([5,7,11,13,17,19].every(p=>{const P=[];for(let x=1;x<p;x++)for(let y=1;y<p;y++)if(x*y%p===1)P.push([x,y]);for(let a=0;a<P.length;a++)for(let b=0;b<a;b++)for(let d=0;d<b;d++)if((P[a][0]-P[d][0])*(P[b][1]-P[d][1])===(P[a][1]-P[d][1])*(P[b][0]-P[d][0]))return false;return P.length===p-1}),'xy=1 modulo p: p-1 points without three in line, p up to 19');
// Table 3
const T3=[[34,2.92,550.61],[36,3.70,1721.67],[38,6.77,6029.78],[40,10.96,12016.51],[42,29.79,24653.03],[44,33.24,144613.52]];
console.log('t1 at 44 in hours',(144613.52/3600).toFixed(1));for(const [n,a,b] of T3)console.log(n,'mean',(a+b/384).toFixed(2),'median',(a+b/384*Math.LN2).toFixed(2),'98%',(a+b/384*Math.log(50)).toFixed(2));
for(const f of [Math.LN2,Math.log(50)]){const X=T3.map(r=>r[0]),Y=T3.map(r=>Math.log(r[1]+r[2]/384*f)),mx=X.reduce((a,b)=>a+b)/6,my=Y.reduce((a,b)=>a+b)/6,s=X.reduce((q,x,i)=>q+(x-mx)*(Y[i]-my),0)/X.reduce((q,x)=>q+(x-mx)**2,0);console.log('fit: factor per step of 2:',Math.exp(2*s).toFixed(2),' days at 60:',(Math.exp(my+s*(60-mx))/86400).toFixed(2),' ten days at n=',(mx+(Math.log(864000)-my)/s).toFixed(1))}
console.log('single-run chance for 0.99 with 384:',(1-0.01**(1/384)).toFixed(4),' 1e7 s =',(1e7/86400).toFixed(1),'days');
console.log(bad?bad+' FAILED':'all passed');
