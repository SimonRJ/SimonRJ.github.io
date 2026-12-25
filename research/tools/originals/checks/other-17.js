// Checks for the page on R(5,5): node research/tools/originals/checks/other-17.js
// It runs the calculating part of the page's own pictures file and tests the numbers in the notes. The lemmas are tested by other_17.py.
const fs=require('fs'),path=require('path');global.window={};const nul=()=>{};new Function('window','W',fs.readFileSync(path.join(__dirname,'../../../../assets/papers/other-17-viz.js'),'utf8'))(window,{widget:nul,clip:nul,scene:nul,steps:nul,lesson:nul});
const O=window.OTHER17,{C2,PR,GR,circ,group,links,near,far,Rm,KL,LOSS,LEV,EM,sum,span}=O;let ok=0,bad=0;const T=(c,m)=>{c?ok++:(bad++,bad<20&&console.log('BAD',m))};
// the sum is always 0, and the four counts of triples
let q=7;const rnd=k=>(q=q*48271%2147483647)%k;
for(let it=0;it<800;it++){const n=3+rnd(10),p=1+rnd(9),M=GR(n,PR(n).filter(()=>rnd(10)<p)),t=[0,0,0,0];for(let a=0;a<n;a++)for(let b=a+1;b<n;b++)for(let c=b+1;c<n;c++)t[M[a][b]+M[a][c]+M[b][c]]++;const D=span(n).map(v=>near(M,v).length),P=sum(span(n).map(v=>links(M,near(M,v)))),N=sum(span(n).map(v=>links(M,far(M,v))));T(2*N-2*P===sum(D.map(d=>d*(n-2*d))),'sum');T(N===t[1]&&P===3*t[3]&&links(M,span(n))*(n-2)===t[1]+2*t[2]+3*t[3]&&sum(D.map(C2))===t[2]+3*t[3],'triples')}
// six people, record circles
for(let m=0;m<32768;m++){const M=GR(6,PR(6).filter((_,i)=>m>>i&1));T(group(M,3,1)||group(M,3,0),'six')}
for(const [n,[S,a,b]] of Object.entries(O.RING)){const M=circ(+n,S);T(!group(M,a,1)&&!group(M,b,0),'ring '+n);T(+n===Rm(a,b)-1,'record '+n)}
{const M=circ(13,O.RING[13][0]);T(span(13).every(v=>near(M,v).length===8),'13 people, 8 friends')}
{const M=circ(41,[2,3,4,6,7,9,10,11,15,16]);T(!group(M,5,1)&&!group(M,5,0),'41')}
// all graphs without 3 strangers and 5 friends on 10 to 13 people have large degrees: general bound
for(const [n,d] of [[10,5],[11,6],[13,8]])T(n-1-4===d,'degree');
// levels, classes, thresholds
const S=n=>sum(LEV[n].map(x=>x[1]));T(S(24)===4428&&S(23)===340699&&S(22)===31109&&S(21)===31&&S(24)+S(23)+S(22)+S(21)===376267,'lists');T(4428*24+340699*23+31109*22+31*21===8627398,'marks');
for(const n of [21,22,23,24])T(LEV[n][0][0]===EM[n-1][1],'largest '+n);
const ordinary={24:126,23:118,22:112,21:106},con=d=>-d*(46-2*d)/2,add=(d,a,b)=>C2(45-d)-b-a+con(d);
T([24,23,22,21].map(con).join()==='24,0,-22,-42','constants');T([24,23,22,21].map(d=>add(d,ordinary[d],ordinary[45-d])).join()==='2,1,1,2','ordinary people');
const lim={24:127,23:118,22:112,21:106};for(const [d,x] of [[24,104],[23,119],[22,135],[21,149]])T(C2(45-d)-lim[45-d]===x&&-x+lim[d]+1===con(d),'line '+d);
for(const [s,n,a,b,o,k] of KL)T((n===24?127:o)-b>=-LOSS[k-1]&&b===(k===1?EM[n-1][1]:b)&&(k===1||o-b===-LOSS[k-1]),'loss '+s);
T(add(23,117,113)===1&&add(23,118,112)===1&&add(24,127,106)===1,'other limits');T(C2(24)-132-132-12===0,'49');
// Proposition 5.3: both claims, then the balance
for(let a=21;a<60;a++)for(let m=3;m<=4;m++)for(let k=0;k+m<=4;k++){const r=Math.max(0,a-5*m-2*k);T(m===4?k===0&&r>0||k>0:m+k>=5||k+r>=5,'first claim')}
let left=0;const kinds=a=>{const R=[];for(let m=0;m<=4;m++)for(let n=0;n<=a;n++){if(a>=21&&m>2)continue;if(a>=23&&!(m===2?a===23&&n===13:n>=a-21))continue;R.push([m,n])}return R};
for(let a=23;a<=60;a++)for(let b=0;b<=a;b++)for(const [m,n] of kinds(a))for(const [M,N] of kinds(b))if(a+b>=46+Math.max(n-M,0)+Math.max(N-m,0))left++;T(left===0,'balance '+left);
for(let j=0;j<=3;j++){const p=C2(j),t=j===3?1:0,u=j?1:0;T(j-p+t===u&&2*j/3-p/3<=u+1e-12&&j/2-t/2<=u,'one person in '+j+' sets')}
T(2*44/3-42/3>15&&2*39/3-24/3>17&&63/2-6>25&&60/2-6>23&&22*7/2<EM[21][0],'cases');
// which pairs are glued: (1) to (5), and every pair but the smallest class with itself
let none=0;for(let i=0;i<7;i++)for(let j=0;j<7;j++){const r=O.RULE(i,j);T(r===O.RULE(j,i),'rule');if(!r){none++;T(i===6&&j===6,'left out')}}T(none===1,'one pair');
// forced steps
{const L=O.chain(5),A=[];L.forEach(s=>s.x&&A.push([...s.x.split(',').map(Number),s.v]));const M=GR(5,A.filter(x=>x[2]));T(A.length===10&&!group(M,3,1)&&!group(M,3,0),'five');T(O.chain(6).at(-1).bad,'six ends')}
T(O.fits([[0,1],[1,0]],[[0,1],[1,0]]).length===2,'two ways');
// the table: total, and numbers in the text
const N=[1,2,4,10,28,114,627,5588,81321,1915582,67445833,3215449959,184701427544,1.113e13,5.96e14,2.32e16,5.176e17,4.98e18,1.47e19,8.57e18,5.6e17,1.8e15,9e10,352366];T(Math.abs(sum(N)/2.93e19-1)<.005,'total');T(String(2n**1035n).length===312&&C2(46)===1035,'digits');
// small rows of the table by listing all graphs up to names
let G=[[[0]]];for(let n=2;n<=6;n++){const seen=new Map(),perm=[];const go=p=>p.length===n?perm.push(p):span(n).forEach(x=>p.includes(x)||go([...p,x]));go([]);const E=PR(n),idx={};E.forEach(([a,b],i)=>idx[a+','+b]=idx[b+','+a]=i);let cnt=0,lo=99,hi=0;const vis=new Uint8Array(1<<E.length);for(let m=0;m<1<<E.length;m++){if(vis[m])continue;for(const p of perm){let k=0;for(let i=0;i<E.length;i++)if(m>>i&1)k|=1<<idx[p[E[i][0]]+','+p[E[i][1]]];vis[k]=1}const M=GR(n,E.filter((_,i)=>m>>i&1));if(group(M,4,1)||group(M,5,0))continue;cnt++;const e=links(M,span(n));lo=Math.min(lo,e);hi=Math.max(hi,e)}T(cnt===N[n-1]&&lo===EM[n-1][0]&&hi===EM[n-1][1],'row '+n+': '+cnt+' '+lo+' '+hi)}
console.log(ok+' passed, '+bad+' failed');process.exit(bad?1:0);
