// Part III of the OPAC-001 paper, written from the text: weights, the quotient, the defects, the tests, the best circles and their number.
(root=>{
'use strict';
const mod=(a,p)=>(a%p+p)%p,span=n=>Array.from({length:n},(_,i)=>i),sum=a=>a.reduce((x,y)=>x+y,0),fact=n=>n<2?1:n*fact(n-1);
// P is a table {weight: how many}. The quotient B = P / (z^-h + ... + z^h), or null if it does not divide.
function divide(P,p){const h=(p-1)/2,L=Math.max(0,...Object.keys(P).filter(k=>P[k]).map(k=>Math.abs(k))),R={},B={};for(let i=-L-p;i<=L+p;i++)R[i]=P[i]||0;for(let i=L;i>=-L-1;i--){const v=R[i];if(!v)continue;if(i-h<-L+h)return null;B[i-h]=v;for(let j=0;j<p;j++)R[i-j]-=v}return Object.values(R).some(x=>x)?null:B}
function plan(P,s,p){const B=divide(P,p);if(!B)return null;const L=Math.max(1,...Object.keys(P).map(k=>Math.abs(k)))+2,b=i=>B[i]||0,d={},c={};for(let i=-L-1;i<=L+1;i++)d[i]=Math.max(0,-b(i));d[0]=Math.max(0,-b(0),(s-b(0))/2);let ok=true;for(let i=-L;i<=L;i++){c[i]=b(i)+d[i]-(d[i-1]||0)-(d[i+1]||0);if(c[i]<0)ok=false}if(c[0]+d[0]<s)ok=false;const D=sum(Object.values(d)),n=sum(Object.values(P))/p;return {B,c,d,D,ok,n,W:D?p+1:p-1,V:2*(p-1)*(n+D),L}}
const interval=(i,p)=>{const h=(p-1)/2;return span(p).map(j=>i-h+j)},except=(i,p)=>interval(i,p).map((v,j)=>j===0?v-1:j===p-1?v+1:v);
// the circles of the best action, each in the order of the clock, with its mirror partner (own = its own mirror image)
function deck(P,s,p){const q=plan(P,s,p);if(!q||!q.ok)return null;const out=[],f=Math.min(s,q.c[0]),g=s-f;const add=(kind,i,own)=>out.push({kind,i,own,set:kind==='L'?interval(i,p):except(i,p)});for(let i=-q.L;i<=q.L;i++){span(q.c[i]||0).forEach(k=>add('L',i,i===0&&k<f));span(q.d[i]||0).forEach(k=>add('E',i,i===0&&k<g))}return out}
const inOrder=(set,p)=>[...set].sort((a,b)=>mod(a,p)-mod(b,p)),cost=(set,p)=>{const o=inOrder(set,p),j=o.map((v,i)=>Math.abs(o[(i+1)%p]-v));return {W:Math.max(...o)-Math.min(...o),J:Math.max(...j),V:sum(j)}};
function howMany(P,s,p){const q=plan(P,s,p);if(!q||!q.ok)return 0;const f=Math.min(s,q.c[0]),g=s-f,u=(P[0]-s)/2,v=(q.c[0]-f)/2,r=(q.d[0]-g)/2;let N=fact(s)*2**u*fact(u),D=fact(f)*fact(g)*2**(v+r)*fact(v)*fact(r);for(let i=1;i<=q.L;i++){N*=fact(P[i]||0);D*=fact(q.c[i]||0)*fact(q.d[i]||0)}return N/D}
function brute(P,s,p,each){const X=[];Object.keys(P).map(Number).forEach(w=>span(P[w]).forEach(k=>X.push([w,k])));const id=new Map(X.map((x,i)=>[x.join('/'),i])),I=X.map(([w,k])=>w?id.get(-w+'/'+k):k<s?id.get('0/'+k):id.get('0/'+(s+((k-s)^1)))),F=span(p).map(r=>X.map((_,i)=>i).filter(i=>mod(X[i][0],p)===r)),perms=a=>a.length<2?[a]:a.flatMap((x,i)=>perms([...a.slice(0,i),...a.slice(i+1)]).map(r=>[x,...r])),pp=F.map(perms);let W=1e9,J=1e9,V=1e9,cap=0,capV=1e9,num=0,capE=1e9,any=false;const col=[F[0]];
 const go=r=>{if(r===p){const n=F[0].length,f=[];for(let k=0;k<n;k++)for(let q=0;q<p;q++)f[col[q][k]]=col[(q+1)%p][k];if(X.some((_,i)=>f[I[f[i]]]!==I[i]))return;any=true;let w=0,j=0,v=0,e=0;for(let k=0;k<n;k++){const ws=col.map(c=>X[c[k]][0]),a=Math.max(...ws)-Math.min(...ws);w=Math.max(w,a);if(a>=p)e++;for(let q=0;q<p;q++){const d=Math.abs(ws[(q+1)%p]-ws[q]);j=Math.max(j,d);v+=d}}W=Math.min(W,w);J=Math.min(J,j);V=Math.min(V,v);if(w<=p+1){cap++;capE=Math.min(capE,e);if(v<capV){capV=v;num=1}else if(v===capV)num++}return}for(const q of pp[r]){col[r]=q;go(r+1)}};go(1);return {W,J,V,cap,capV,num,capE,any}}
// words of p places with three ones
const words=p=>{const h=(p-1)/2,P={};let s=0;for(let a=-h;a<=h;a++)for(let b=a+1;b<=h;b++)for(let c=b+1;c<=h;c++){P[a+b+c]=(P[a+b+c]||0)+1;if(a===-c&&b===0)s++}return {P,s}};
const E={mod,divide,plan,deck,interval,except,inOrder,cost,howMany,brute,words};
if(typeof module!=='undefined')module.exports=E;else root.OPACCYCLE=E;
})(typeof window!=='undefined'?window:globalThis);
