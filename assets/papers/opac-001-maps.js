// Sections 6, 7 and 8 of the OPAC-001 paper, written from the text: removing the ports, the boundary rule, and the strip move.
(root=>{
'use strict';
const X=typeof module!=='undefined'?require('./opac-001-walks.js'):root.OPACWALK,mod=X.mod,rank=X.rank,key=l=>l.join();
const conj=l=>Array.from({length:l[0]||0},(_,i)=>l.filter(x=>x>i).length);
const cls=(p,n,r)=>X.partitions(n).filter(l=>mod(rank(l)-r,p)===0);
// Section 6. F maps [row, port] to [column, port]; all rounds are recorded.
function reduce(rows,cols,d,F){const G=new Map(),id=(v,i)=>v*d+i;let f=[],inv=[];rows.forEach((x,v)=>{for(let i=0;i<d;i++){const [y,j]=F(v,i);f[id(v,i)]=id(y,j);inv[id(y,j)]=id(v,i)}});
 let A=rows.map((_,i)=>i),B=cols.map((_,i)=>i);const rounds=[];while(A.length){const acc=new Map(),back=new Map(),prop=A.map(v=>[v,Math.floor(f[id(v,0)]/d),f[id(v,0)]%d]);
  for(const y of B)for(let j=0;j<d;j++)if(inv[id(y,j)]%d===0){const x=Math.floor(inv[id(y,j)]/d);acc.set(x,[y,j]);back.set(y,x);break}
  const nf=[],ni=[],paths=new Map();A=A.filter(v=>!acc.has(v));for(const v of A)for(let i=0;i<d;i++){let q=f[id(v,i)];const path=[[v,i],[Math.floor(q/d),q%d]];while(back.has(Math.floor(q/d))){const x=back.get(Math.floor(q/d)),i2=q%d;path.push([x,i2]);q=f[id(x,i2)];path.push([Math.floor(q/d),q%d])}nf[id(v,i)]=q;ni[q]=id(v,i);paths.set(id(v,i),path)}
  rounds.push({prop,acc:new Map([...acc].map(([x,[y]])=>[x,y])),port:acc,paths});acc.forEach(([y],x)=>G.set(x,y));B=B.filter(y=>!back.has(y));f=nf;inv=ni}
 return {g:rows.map((_,i)=>G.get(i)),rounds}}
const ports={};
function seedMaps(p,n){const k=p+'/'+n;if(ports[k])return ports[k];const h=(p-1)/2,d=p===5?5:14,out=[];for(let r=0;r<h;r++){const R=cls(p,n,r),C=cls(p,n,r+1),at=new Map(C.map((l,i)=>[key(l),i])),W=reduce(R,C,d,(v,i)=>{const [l,j]=X.wire(p,n,r,R[v],i);return [at.get(key(l)),j]});out.push({R,C,rounds:W.rounds,to:new Map(R.map((l,i)=>[key(l),C[W.g[i]]])),from:new Map(R.map((l,i)=>[key(C[W.g[i]]),l]))})}return ports[k]=out}
// the action built from the maps g_0 ... g_(h-1) out of the class A_0
function action(p,g){const h=(p-1)/2,B=(r,l)=>{r=mod(r,p);if(r>h)return conj(B(p-r,conj(l)));for(let j=0;j<r;j++)l=g[j].to.get(key(l));return l},I=(r,l)=>{r=mod(r,p);if(r>h)return conj(I(p-r,conj(l)));for(let j=r-1;j>=0;j--)l=g[j].from.get(key(l));return l};return l=>{const r=mod(rank(l),p);return B(r+1,I(r,l))}}
const f=(p,n)=>action(p,seedMaps(p,n));
// Section 7
function word(n,l){let b=n,w='';for(const x of l){while(b>x){w+='0';b--}w+='1'}return w.padEnd(2*n+1,'0')}
function decode(n,w){let b=n;const l=[];for(const c of w){if(c==='0')b--;else l.push(b)}return l}
const tables={};
function counts(p,n){const k=p+'/'+n;if(tables[k])return tables[k];const M=new Map(),C=(a,b,s,e)=>{s=mod(s,p);if(!a)return s===0?1:0;if(b<=0)return 0;const q=((a*(n+1)+b)*p+s)*2+e;let v=M.get(q);if(v===undefined){v=C(a,b-1,s,e)+(b<=a?C(a-b,b,s+1-e*b,0):0);M.set(q,v)}return v};
 return tables[k]=(r,u)=>{let a=n,b=n,s=r,e=1;for(const c of u){if(c==='1'){if(a<=0||b>a||b<=0)return 0;a-=b;s=s+1-e*b;e=0}else if(a>0){b--;if(b<0)return 0}else b--}return C(a,b,s,e)}}
function transfer(p,n,r,t,l,trace){const C=counts(p,n),w=word(n,l),d=2*n+1;let v='',col=Array.from({length:d+1},(_,i)=>C(r,w.slice(0,i)));for(let s=0;s<d;s++){const next=j=>{const c=[C(t,v+j)];for(let i=0;i<d;i++){const m=col[i],x=col[i+1],y=c[i];c.push(m===0?0:w[i]===j?Math.floor(x*y/m):Math.ceil(x*y/m))}return c};let c=next('1'),j='1';if(!c[d]){c=next('0');j='0'}if(trace)trace.push({v,w,j,margin:[C(t,v+'0'),C(t,v+'1')]});v+=j;col=c}return decode(n,v)}
function boundary(p,n){const h=(p-1)/2,B=(r,l)=>{r=mod(r,p);return !r?l:r>h?conj(transfer(p,n,0,p-r,conj(l))):transfer(p,n,0,r,l)},I=(r,l)=>{r=mod(r,p);return !r?l:r>h?conj(transfer(p,n,p-r,0,conj(l))):transfer(p,n,r,0,l)};return l=>{const r=mod(rank(l),p);return B(r+1,I(r,l))}}
// Section 8
const durfee=l=>l.filter((x,i)=>x>i).length;
function ab(l){const D=durfee(l),c=conj(l),a=[],b=[];for(let i=1;i<=D;i++){a.push(c.filter((x,q)=>q>=D&&x===i).length);b.push(l.filter((x,q)=>q>=D&&x===i).length)}return {D,a,b}}
function unab({D,a,b}){const R=Array(D).fill(D),low=[];a.forEach((m,i)=>{for(let q=0;q<=i;q++)R[q]+=m});b.forEach((m,i)=>{for(let q=0;q<m;q++)low.push(i+1)});return [...R,...low.reverse()]}
function blocks(p,L){const c=Math.floor(L/(2*p)),o=[];for(let q=0;q<c;q++)o.push(q*p);const m=L-2*p*c;if(m>=p&&m%2)o.push(c*p+(m-p)/2);for(let q=c-1;q>=0;q--)o.push(L-(q+1)*p);return o}
function strip(p,l,step=1){const o=ab(l),h=(p-1)/2;for(let i=0;i<o.D;i++){const L=o.a[i]+o.b[i]+1,j=blocks(p,L).find(j=>o.a[i]>=j&&o.a[i]<j+p);if(j===undefined)continue;const n=j+mod(o.a[i]-j+step*(h+1),p),e=n-o.a[i];o.a[i]=n;o.b[i]-=e;return {to:unab(o),i:i+1,j,L,e}}return null}
function mixed(p,n){const h=(p-1)/2,s=seedMaps(p,n),inU=l=>!!strip(p,l),g=[];for(let j=0;j<h;j++){const to=new Map(),from=new Map();s[j].R.filter(l=>!inU(l)).forEach(x=>{let y=s[j].to.get(key(x));while(inU(y))y=s[j].to.get(key(strip(p,y,-1).to));to.set(key(x),y);from.set(key(y),x)});g.push({to,from})}const c=action(p,g);return l=>{const q=strip(p,l);return q?q.to:c(l)}}
const cells=(l,m)=>l.reduce((t,x,i)=>t+Math.max(0,x-(m[i]||0)),0);
const E={conj,key,cls,reduce,seedMaps,f,word,decode,counts,transfer,boundary,durfee,ab,unab,blocks,strip,mixed,cells,action};
if(typeof module!=='undefined')module.exports=E;else root.OPACMAP=E;
})(typeof window!=='undefined'?window:globalThis);
