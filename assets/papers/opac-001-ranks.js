// Parts IV and V of the OPAC-001 paper: ranks, cranks, the mirror of the crank, best circles for them, and the five-core crank.
(root=>{
'use strict';
const cm=typeof module!=='undefined',X=cm?require('./opac-001-walks.js'):root.OPACWALK,Z=cm?require('./opac-001-cycles.js'):root.OPACCYCLE,M=cm?require('./opac-001-maps.js'):root.OPACMAP,{mod,rank}=X,conj=M.conj,sum=a=>a.reduce((x,y)=>x+y,0);
const count=(L,w)=>{const P={};L.forEach(l=>{const v=w(l);P[v]=(P[v]||0)+1});return P};
const modrank=l=>l.length===1?l[0]-2:l[0]===1?2-l.length:rank(l);
const ones=l=>l.filter(x=>x===1).length,crank=l=>{const u=ones(l);return u?l.filter(x=>x>u).length-u:l[0]},modcrank=p=>l=>l.length===1?l[0]-p:l[0]===1?p-l.length:crank(l);
// The mirror of the crank (Berkovich and Garvan)
function pseudo(l){const u=ones(l);if(!u)return[...l.slice(1),...Array(l[0]).fill(1)];const v=l.filter(x=>x>u).length;if(!v)return[u,...l.filter(x=>x>1)].sort((a,b)=>b-a);const al=l.filter(x=>x>1&&x<=u),big=l.filter(x=>x>u).map(x=>x-u-1).filter(x=>x),c=conj(big),be=c.filter(x=>x>1),e=c.filter(x=>x===1).length;
 // data (u,al;v,be;e) -> (v,be;u,al;e)
 const back=conj([...al,...Array(e).fill(1)]);const L=Array.from({length:u},(_,i)=>(back[i]||0)+v+1);return[...L,...be,...Array(v).fill(1)]}
// numbers of partitions, large sizes: P(n) by the pentagonal rule
const PN=[1n];function P(n){if(n<0)return 0n;for(let m=PN.length;m<=n;m++){let t=0n;for(let i=1;;i++){const a=m-i*(3*i-1)/2,b=m-i*(3*i+1)/2;if(a<0)break;const v=PN[a]+(b>=0?PN[b]:0n);t+=i%2?v:-v}PN[m]=t}return PN[n]}
function selfs(n){const a=[1n,...Array(n).fill(0n)];for(let j=1;j<=n;j+=2)for(let i=n;i>=j;i--)a[i]+=a[i-j];return a}
const T2=j=>j*(j-1)/2;
// number of partitions of N with modified rank m >= 0, and with ordinary crank m >= 0
function modrankCount(N,m){m=Math.abs(m);let t=0n;for(let j=1;;j++){const w=N-j*m-j*(3*j-1)/2;if(w<0)break;const v=P(w)-P(w-j);t+=j%2?v:-v}return t+(m===N-2?1n:0n)-(m===N-1?1n:0n)}
function crankCount(N,m){m=Math.abs(m);let t=0n;for(let j=1;;j++){const w=N-m*j-T2(j);if(w<0)break;const v=P(w)-P(w-j);t+=j%2?v:-v}return t}
const rankCentre=(p,N)=>{const h=(p-1)/2;let t=0n;for(let m=h;m<=N;m+=p)t+=modrankCount(N,m)-modrankCount(N,m+1);return t};
const crankCentre=(p,b,N)=>{const h=(p-1)/2,a=m=>crankCount(N,m)+(b===1?(m===Math.abs(N-p)?1n:0n)-(m===N?1n:0n):0n);let t=0n;for(let m=b*h;m<=N;m+=b*p)t+=a(m)-a(m+b);return t};
// five-core crank and BG-rank
const boxes=l=>l.flatMap((v,i)=>Array.from({length:v},(_,j)=>[i,j]));
const bg=l=>boxes(l).reduce((t,[i,j])=>t+((i+j)%2?-1:1),0);
function kappa(l){const r=[0,0,0,0,0];boxes(l).forEach(([i,j])=>r[mod(j-i,5)]++);const n=r.map((v,i)=>v-r[(i+1)%5]);/* a0+a4=n0, a1=n1+a0-a4, a2=n2+a1, a3=-n4-a4, a sum 1 */
 for(let a4=-60;a4<=60;a4++){const a0=n[0]-a4,a1=n[1]+a0-a4,a2=n[2]+a1,a3=-n[4]-a4;if(a0+a1+a2+a3+a4===1&&n[3]===-a2+a3-a4)return{a:[a0,a1,a2,a3,a4],k:a1+2*a2+3*a3+4*a4}}return null}
const iscore=(l,t)=>{const k=l.length,s=new Set(l.map((x,i)=>x+k-1-i));for(const b of s)if(b>=t&&!s.has(b-t))return false;return true};
const E={count,modrank,crank,modcrank,pseudo,P,selfs,modrankCount,crankCount,rankCentre,crankCentre,bg,kappa,iscore,ones};
if(cm)module.exports=E;else root.OPACRANK=E;
})(typeof window!=='undefined'?window:globalThis);
