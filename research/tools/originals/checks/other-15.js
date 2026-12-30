// Checks for read/other-15.html (Improved lower bounds for Property B, arXiv 2403.05674v3).
// node research/tools/originals/checks/other-15.js [quick]   everything is worked out from the definitions.
'use strict';
const ok=(c,s)=>{console.log((c?'ok   ':'FAIL ')+s);if(!c)process.exitCode=1};
const memo=new Map();
const C=(n,k)=>{if(k<0||n<0||k>n)return 0;k=Math.min(k,n-k);const key=n*1000+k;let z=memo.get(key);if(z!==undefined)return z;z=1;for(let i=1;i<=k;i++)z=z*(n-k+i)/i;memo.set(key,z);return z};
const B=(n,k)=>{let z=1n;for(let i=1;i<=k;i++)z=z*BigInt(n-k+i)/BigInt(i);return k<0||k>n?0n:z};
const schon=(n,v)=>Math.ceil(v/n*Math.ceil((v-1)/(n-1))-1e-9);
const rnd=(n,v)=>Math.ceil(C(v,n)/(C(v>>1,n)+C(v-(v>>1),n))-1e-9);
// Upper bound for the probability of a critical vertex. pos: positions of the locked vertices (sorted), lA: edges by type (bit mask).
function bound(n,v,pos,lA,cap){
 const s=pos.length,T=1<<s,f=v-s,bits=a=>{let c=0;while(a){c+=a&1;a>>=1}return c};let total=0;
 for(let k=1;k<=v;k++){
  const at=pos.indexOf(k);let before=k-1,L=0,R=0;pos.forEach((p,i)=>{if(p<k){before--;L|=1<<i}else if(p>k)R|=1<<i});const after=f-before-(at<0?1:0);
  let p1=0,p2=0,p3=0;const me=at<0?0:1<<at;
  for(let A=0;A<T;A++){if(!lA[A]||(A&me)!==me||A&R)continue;const a=bits(A),
    pa=at<0?(n-a)/f*C(before,n-a-1)/C(f-1,n-a-1):C(before,n-a)/C(f,n-a);p1+=lA[A]*pa;
    for(let D=0;D<T;D++){if(!lA[D]||(D&me)!==me||D&L)continue;const b=bits(D),cnt=A===D?lA[A]*(lA[A]-1):lA[A]*lA[D];
      p3+=cnt*(at<0?1/f*C(before,n-a-1)/C(f-1,n-a-1)*C(after,n-b-1)/C(f-n+a,n-b-1):C(before,n-a)/C(f,n-a)*C(after,n-b)/C(f-n+a,n-b))}}
  for(let D=0;D<T;D++){if(!lA[D]||(D&me)!==me||D&L)continue;const b=bits(D);p2+=lA[D]*(at<0?(n-b)/f*C(after,n-b-1)/C(f-1,n-b-1):C(after,n-b)/C(f,n-b))}
  if(s===0&&cap!==undefined)p3*=cap/(lA[0]*(lA[0]-1));
  total+=Math.min(p1,p2,p3);
 }
 return total+1e-12; // so that exactly 1 never counts as less (it is exactly 1 for n=5, v=16, m=39)
}
const possible=(n,m)=>{const L=[];for(let v=2*n+1;v<=400;v++)if(schon(n,v)<=m&&rnd(n,v)<=m)L.push(v);return L};
const plain=(n,m,v)=>{const r=Math.ceil(m*n*(n-1)/(v*(v-1))-1e-9);return bound(n,v,[],[m],m*(m-1)-r*(r-1))};
module.exports={C,bound,schon,rnd,possible,plain};
if(require.main!==module)return;
const ns=[5,6,7,8,9],row=(f)=>ns.map(f);
// Table 1
const gr=row(n=>{let b=1e9;for(let v=2*n+1;v<2000;v++)b=Math.min(b,Math.max(schon(n,v),rnd(n,v)));return b});
console.log('Goldberg-Russell',gr.join());ok(gr.join()==='28,51,94,174,328','Table 1, row 1');
const ck=row(n=>{let m=2;const ok1=m=>{let best=9;for(let i=0;i<=500;i++){const x=i/1000;let I=0;const N=400,h=(1-2*x)/N;for(let j=0;j<=N;j++){const u=x+j*h;I+=(j%N?j%2?4:2:1)*(u*(1-u))**(n-1)}I*=h/3;best=Math.min(best,2*m*x**n+m*(m-1)*I)}return best<1};while(ok1(m))m++;return m});
console.log('Cherkashin-Kozik ',ck.join());ok(ck.join()==='27,57,119,248,516','Table 1, row 2');
const dg=row(n=>{let m=gr[n-5]-1;while(possible(n,m).every(v=>plain(n,m,v)<1))m++;return m});
console.log('discrete greedy  ',dg.join());ok(dg.join()==='30,62,126,259,533','Table 1, row 3');
// n=5: where the sum in (8) beats (5). v=25 needs (12): 30 edges, degrees at least 6 with sum 150, so all are 6 and gamma<=25*6*5=750.
{const g=range=>range.filter(v=>plain(5,Math.max(schon(5,v),rnd(5,v)),v)<1),r=[];for(let v=11;v<=40;v++)r.push(v);const six=bound(5,25,[],[30],750);
 ok(g(r).join()==='17,19,20,21,22,23,24'&&plain(5,30,25)>1&&six<1,'n=5: gain at '+g(r).join()+', and at 25 with gamma<=750: '+six.toFixed(4))}
// one locked vertex
const one=(n,m,v)=>{let w=0;for(let l=Math.ceil((v-1)/(n-1));l<=Math.floor(m*n/v);l++)w=Math.max(w,bound(n,v,[Math.ceil(v/2)],[m-l,l]));return w};
const o1=row(n=>{let m=dg[n-5]-1;while(possible(n,m).every(v=>plain(n,m,v)<1||one(n,m,v)<1))m++;return m});
console.log('one locked       ',o1.join());ok(o1.join()==='31,63,127,261,537','Section 3, one locked vertex');
// The counting argument for two locked vertices, done exactly. Vertex 1 has the smallest degree a. Every other vertex j has a degree b>=a
// and lies in c>=1 edges with vertex 1. The sums of b and c over all partners are known. A partner is bad if the bound is not below 1.
// If the partners cannot all be bad, one of them gives a proper colouring.
function open(n,m,v){
 const c=Math.ceil(v/2),res=[];
 for(let a=Math.ceil((v-1)/(n-1));a<=Math.floor(m*n/v);a++){
  if(bound(n,v,[c],[m-a,a])<1)continue;
  const X=m*n-a*v,Y=a*(n-1)-(v-1),N=v-1,bad=[];let zero=false;
  for(let x=0;x<=X;x++)for(let y=0;y<=Math.min(Y,a-1);y++){const b=a+x,j=1+y;if(j>b)continue;const l=[m-a-b+j,a-j,b-j,j];if(l[0]<0)continue;
   if([[c,c+1],[c-1,c]].some(q=>bound(n,v,q,l)<1||bound(n,v,q,[l[0],l[2],l[1],l[3]])<1))continue;
   if(x+y===0)zero=true;else bad.push([x,y])}
  // largest and smallest number of nonzero partners that reach the sums (X,Y)
  const W=Y+1,hi=new Int32Array((X+1)*W).fill(-1),lo=new Int32Array((X+1)*W).fill(1e9);hi[0]=lo[0]=0;
  for(let x=0;x<=X;x++)for(let y=0;y<=Y;y++)for(const [dx,dy] of bad)if(dx<=x&&dy<=y){const h=hi[(x-dx)*W+y-dy],w=lo[(x-dx)*W+y-dy];if(h>=0){hi[x*W+y]=Math.max(hi[x*W+y],h+1);lo[x*W+y]=Math.min(lo[x*W+y],w+1)}}
  const h=hi[X*W+Y],w=lo[X*W+Y];
  if(h>=0&&w<=N&&(zero||h>=N))res.push([v,a]);
 }
 return res;
}
const opens=(n,m)=>possible(n,m).filter(v=>plain(n,m,v)>=1).flatMap(v=>open(n,m,v));
for(const [n,m] of [[5,30],[6,63],[7,127],[8,262],[9,537]])ok(!opens(n,m).length,`m(${n}) >= ${m+1}: every hypergraph with ${m} edges has a good second vertex`);
// three locked vertices, n=5, m=31: the three smallest degrees a<=b<=c, every pair in at least one edge (so a vertex of degree a has 4a-(v-1) repeats to give away), all orders and three places in the middle
{const perms=[[0,1,2],[0,2,1],[1,0,2],[1,2,0],[2,0,1],[2,1,0]];let worst=0,cases=0;const badc=[];
 for(const v of possible(5,31).filter(v=>plain(5,31,v)>=1)){const c=Math.ceil(v/2);
  for(let a=Math.ceil((v-1)/4);a*v<=155;a++)for(let b=a;a+b*(v-1)<=155;b++)for(let d=b;a+b+d*(v-2)<=155;d++)for(let x=1;x<=a;x++)for(let y=1;y<=a&&x+y-2<=4*a-(v-1);y++)for(let z=1;z<=b&&x+z-2<=4*b-(v-1)&&y+z-2<=4*d-(v-1);z++)for(let w=0;w<=Math.min(x,y,z);w++){
   const L=[0,a-x-y+w,b-x-z+w,x-w,d-y-z+w,y-w,z-w,w];if(L.some(q=>q<0))continue;L[0]=31-L.reduce((p,q)=>p+q,0);if(L[0]<0)continue;
   cases++;let best=9;for(const p of perms){const M=Array(8).fill(0);for(let A=0;A<8;A++){let D=0;for(let i=0;i<3;i++)if(A>>i&1)D|=1<<p[i];M[D]+=L[A]}for(const s of [c-1,c-2,c])best=Math.min(best,bound(5,v,[s,s+1,s+2],M))}
   worst=Math.max(worst,best);if(best>=1)badc.push([v,a,b,d,x,y,z,w].join('/'))}}
 ok(!badc.length,`m(5) >= 32: ${cases} cases with three locked vertices, largest bound ${worst.toFixed(5)} `+badc.slice(0,12).join(' '))}
// the worked case n=6, m=63
ok(6*63===378&&39*9===351,'n=6: 378 and 351');console.log('     room above degree 9 for v=39..42:',[39,40,41,42].map(v=>378-9*v).join(),' excess pairs:',[39,40,41,42].map(v=>45-(v-1)).join());
ok([39,40,41,42].every(v=>{const c=Math.ceil(v/2);return Math.min(bound(6,v,[c,c+1],[46,8,8,1]),bound(6,v,[c-1,c],[46,8,8,1]))<1}),'n=6: L1=L2=9, L12=1 works for v=39..42');
// The paper says every degree is at least 9. Degree 8 needs a word: v=39 falls with one locked vertex. For v=40 and 41 vertex 1 has 40 meetings, so at
// least 38 partners are met once, and one of these has degree at most 10 (else 38*11=418 > 378-8). That pair works.
ok(bound(6,39,[20],[55,8])<1&&38*11>370&&[40,41].every(v=>[8,9,10].every(b=>Math.min(...[[0,1],[-1,0]].map(([i,j])=>bound(6,v,[Math.ceil(v/2)+i,Math.ceil(v/2)+j],[56-b,7,b-1,1])))<1)),'n=6: smallest degree 8 is excluded too');
// Section 4, exact
const fact=n=>{let z=1n;for(let i=2n;i<=BigInt(n);i++)z*=i;return z},cat=n=>B(2*n,n)/BigInt(n+1);
let good=true;for(let n=2;n<=60;n++){const h=B(2*n+1,n);if(2n*h!==cat(n+1)*BigInt(n+2))good=false;if((cat(n)%2n===1n)!==(((n+1)&n)===0))good=false}ok(good,'half Catalan number, odd exactly for n=2^k-1 (n<=60)');
const T=[];for(let k=3;k<=7;k++)T.push([2**k-2,1n]);for(let r=1;r<=6;r++)for(let k=1;k<=3;k++){const n=2**r*(4**k+1)-2;if(n<200)T.push([n,4n])}
ok(T.every(([n,x2])=>{ // x = x2/2 with 2m = C+x2 ; everything times 2 or 4
 const C1=cat(n+1),N=BigInt(n),L0n=C1*N,L0d=2n*(2n*N+1n);if(L0n%L0d)return false;const L0=L0n/L0d;
 const num=L0*(N-1n),den=2n*N;if(num%den===0n||4n*num%den)return false; // L12^0 not whole, 4 L12^0 whole
 let fr=num%den;fr=fr<den-fr?fr:den-fr;            // distance = fr/den
 const x=x2;                                        // 2x
 return x*den<2n*N*fr&&x+1n-N<0n}),'Theorem 2: every step for '+T.map(t=>t[0]).sort((a,b)=>a-b).join());
{const n=2,L=cat(3);console.log('     n=2 (k=2) is left out: m(2,5)=3 (a triangle), but the formula would say',Number(L+3n)/2)}
console.log('     n=6:',Number(cat(7)+3n)/2,' n=8:',Number(cat(9))/2+3);
// Steiner systems: S(3,4,v) needs v = 2,4 mod 6; n = 3 and 5 reach the bound, n = 4 does not
{const need=v=>[0,1,2].every(i=>{const a=C(v-i,3-i),b=C(4-i,3-i);return Math.abs(a/b-Math.round(a/b))<1e-9});const g=[];for(let v=5;v<30;v++)if(need(v))g.push(v);ok(g.every(v=>v%6===2||v%6===4)&&g.length===8,'S(3,4,v) needs v = 2 or 4 mod 6: '+g.join())}
// small cases by trying all colourings
const mono=(E,v)=>{for(let c=0;c<1<<v;c++)if(E.every(e=>(c&e)!==0&&(c&e)!==e))return c;return -1};
const fano=[[0,1,2],[0,3,4],[0,5,6],[1,3,5],[1,4,6],[2,3,6],[2,4,5]].map(e=>e.reduce((a,i)=>a|1<<i,0));
ok(mono(fano,7)<0&&fano.every((_,i)=>mono(fano.filter((__,j)=>j!==i),7)>=0),'Fano plane: 7 triples, no proper colouring; without any one triple there is one');
const QR=[1,3,4,5,9],bl=new Set(),st=[QR.concat()];// S(4,5,11): the orbit under x+1 and the group PSL(2,11) of 660
{const F=11,inv=x=>{for(let i=1;i<F;i++)if(i*x%F===1)return i};const base=[];const sub=(s,k,from,cur,out)=>{if(cur.length===k){out.push(cur.slice());return}for(let i=from;i<s;i++){cur.push(i);sub(s,k,i+1,cur,out);cur.pop()}};
 const five=[];sub(11,5,0,[],five);const masks=five.map(a=>a.reduce((x,i)=>x|1<<i,0)),pc=x=>{let c=0;while(x){x&=x-1;c++}return c};const res=[];const cyc=m=>{const o=new Set();for(let mul of QR)for(let t=0;t<11;t++){let z=0;for(let i=0;i<11;i++)if(m>>i&1)z|=1<<((i*mul+t)%11);o.add(z)}return [...o]};
 const orb=[],seen=new Set();for(const m of masks)if(!seen.has(m)){const o=cyc(m);o.forEach(x=>seen.add(x));if(o.every((x,i)=>o.every((y,j)=>j<=i||pc(x&y)<4)))orb.push(o)}
 let found=null;const go=(i,cur)=>{if(found)return;if(cur.length===66){found=cur;return}if(cur.length>66||i===orb.length)return;if(orb[i].every(x=>cur.every(y=>pc(x&y)<4)))go(i+1,cur.concat(orb[i]));go(i+1,cur)};go(0,[]);
 ok(found&&mono(found,11)<0,'S(4,5,11): 66 blocks, no proper colouring, equals C_6/2 = '+Number(cat(6))/2)}
