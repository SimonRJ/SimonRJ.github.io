// The two constructions of Li, Lin and Zang (arXiv:2612.39290v1), written out from the paper by this library.
const LLZ=(()=>{
const mod=(a,b)=>((a%b)+b)%b,sum=l=>l.reduce((a,b)=>a+b,0),key=l=>l.join(','),
 parts=(n,m=n)=>n?Array.from({length:Math.min(n,m)},(_,i)=>Math.min(n,m)-i).flatMap(k=>parts(n-k,k).map(r=>[k,...r])):[[]],
 conj=l=>l.length?Array.from({length:l[0]},(_,i)=>l.filter(x=>x>i).length):[],rank=l=>l.length?l[0]-l.length:0,
 crank=l=>{const w=l.filter(x=>x===1).length;return w?l.filter(x=>x>w).length-w:l[0]};
// Section 3: move a row to a column, or back. The threshold s says which.
const theta=(l,s)=>{const w=l[0]||0;if(rank(l)>=s){const j=w-s-1,mu=l.slice(1);while(mu.length<j)mu.push(0);return[mu.map(x=>x+1),1,w,j]}
 const i=l.length+s-2,mu=l.filter(x=>x>1).map(x=>x-1);return[i?[i,...mu]:mu,-1,l.length,i]};
// Section 4: the bijection U_v, with every state it passes.
const U=(m,N,v,l,sg=1,log)=>{const k=(m-1)/2,L=k+2,rep=x=>mod(x+k,m)-k,g=(l,x)=>2*rank(l)+x-1,jx=(l,x)=>mod(g(l,x)*(m+1)/2,m),b=sg*rep(-4*v),
  wo=(l,x)=>{const u=g(l,x)-2*jx(l,x);return u>=0?u:u+2*v};
 let x=b,w=wo(l,x),d=0,z=[];if(jx(l,b)>=v)return null;
 for(;;){const s=(w+1-x)/2+3*d,row={l,x,w,d,z:[...z],s};let e;[l,e]=theta(l,s);d+=e;row.to=l;row.up=e>0;row.d2=d;log&&log.push(row);
  if(d){x=2*L*d-x;row.k='K1';continue}
  const p=mod(w,m)===0?w+2*v:w-2*v,G=g(l,x);if(0<=p&&p<=G||G<p&&p<0){w=p;row.k='K2';continue}
  if(mod(x,m)===0){x=-x;row.k='K3'}else if(Math.abs(x)>k){z.push(Math.abs(x));x=rep(x);row.k='K4'}
  else if(z.length){const u=z.pop();x=mod(u-x,m)===0?u:-u;row.k='K5'}else{row.k='end';return l}
  w=wo(l,x)}};
// Section 5: from the bijections U_v to the permutation S.
const rankCycles=(m,N)=>{const k=(m-1)/2,all=parts(N),A={},rep=x=>mod(x+k,m)-k,jx=(l,x)=>mod((2*rank(l)+x-1)*(m+1)/2,m),of={};all.forEach(l=>{of[key(l)]=l;(A[mod(rank(l),m)]??=[]).push(l)});
 const C=s=>key(conj(of[s])),bar=v=>{const f={},x=rep(-4*v);all.forEach(l=>{if(jx(l,x)<v)f[key(l)]=key(U(m,N,v,l))});const Y=new Set(Object.values(f)),o={};for(const a in f)if(!Y.has(a)){let y=f[a];while(y in f)y=f[y];o[a]=y}return o},inv=f=>Object.fromEntries(Object.entries(f).map(([a,b])=>[b,a]));
 const B=inv(bar(k)),u1=bar(1),D={},A0=A[0].map(key);let i2;
 if(m===5)A0.forEach(l=>D[l]=C(u1[C(l)]));else{const i1=inv(u1);i2=inv(bar(2));A0.forEach(l=>D[l]=i1[i2[l]])}
 const be={},we={};A0.forEach(l=>{be[B[l]]=[l,1];be[B[D[l]]]=[l,2]});A[k].map(key).forEach(u=>{we[u]=[u,1];we[C(u)]=[u,2]});
 const M={},done=new Set(),cycles=[];A0.forEach(l0=>{if(done.has(l0))return;const seq=[];let l=l0,out=1;do{const e=out===1?B[l]:B[D[l]],[u,o]=we[e],e2=o===1?C(u):u;seq.push({l,f:out===1,e,u,g:o===2,e2});done.add(l);const[l2,o2]=be[e2];l=l2;out=3-o2}while(l!==l0);
  const n=2*seq.length,f=seq.filter(a=>a.f).length+seq.filter(a=>a.g).length;let next=true;if(2*f<n)next=false;else if(2*f===n){let h=0;const H=[];seq.forEach(a=>{h+=a.f?1:-1;H.push([h,0]);h+=a.g?1:-1;H.push([h,1])});const mx=Math.max(...H.map(q=>q[0]));next=H.find(q=>q[0]===mx)[1]===0}
  seq.forEach((a,i)=>M[next?a.l:seq[(i+1)%seq.length].l]=a.u);cycles.push({seq,f,b:n-f})});
 const psi={0:l=>l,1:l=>C(D[C(l)])};if(m===7)psi[2]=l=>i2[l];psi[k]=l=>M[l];
 const rows=A0.map(l=>Array.from({length:m},(_,i)=>i<=k?psi[i](l):C(psi[m-i](C(l))))),S={};rows.forEach(r=>r.forEach((x,i)=>S[x]=r[(i+1)%m]));return{rows:rows.map(r=>r.map(x=>of[x])),S,cycles}};
// ---- Sections 7 to 11: the crank ----
const COL={5:[2],7:[2,3],11:[2,5,7,3]},tri=h=>h*(h+1)/2,ins=(l,u)=>{const o=[...l,u];return o.sort((a,b)=>b-a)},del=(l,u)=>{const o=[...l];o.splice(o.indexOf(u),1);return o};
const T=(X,V,ok=()=>true)=>{const c=[...X,...V].filter(ok);if(!c.length)return null;const u=Math.min(...c);return X.includes(u)?[del(X,u),ins(V,u),u]:[ins(X,u),del(V,u),u]};
const code=(X,V,n)=>{const h=X.length-V.length-n,c=1+Math.max(0,...V),z=[...X];for(let v=0;v<=c;v++)if(v?!V.includes(v):!n)z.push(-v);return[z.map((a,r)=>a-h+r).filter(a=>a>0),h]};
const decode=(t,h)=>{const c=Math.max(1,t.length-h)+1,k=c+1+h,z=Array.from({length:k},(_,r)=>(t[r]||0)+h-r),X=z.filter(a=>a>0),V=[];for(let v=1;v<=c;v++)if(!z.includes(-v))V.unshift(v);return[X,V,z.includes(0)?0:1]};
const franklin=F=>{if(!F.length)return null;const s=F.at(-1);let t=1;while(t<F.length&&F[t]===F[t-1]-1)t++;if(t===F.length&&(s===t||s===t+1))return null;return s<=t?F.slice(0,-1).map((x,i)=>i<s?x+1:x):[...F.map((x,i)=>i<t?x-1:x),t]};
const clone=X=>({...X,A:[...X.A],f:[...X.f],b:[...X.b]});
const R=(X,m)=>{X=clone(X);const c=COL[m],am=(m-5)/2;let t;
 if(t=T(X.A[1],X.P)){[X.A[1],X.P]=t;return[X,'R1',t[2]]}if(t=T(X.A[m-1],X.M)){[X.A[m-1],X.M]=t;return[X,'R2',t[2]]}
 if(m===5&&(t=franklin(X.D))){X.D=t;return[X,'R3']}
 const E=c.map((q,i)=>code(X.A[q],X.A[m-q],i?X.f[i-1]:X.e)),back=()=>c.forEach((q,i)=>{const[a,b,n]=decode(...E[i]);X.A[q]=a;X.A[m-q]=b;if(i)X.f[i-1]=n;else X.e=n});
 if(t=T(X.A[0],E[0][0])){[X.A[0],E[0][0]]=t;back();return[X,'S1',t[2]]}
 if(m>5&&(t=T(X.D,E[1][0]))){[X.D,E[1][0]]=t;back();return[X,'S2',t[2]]}
 if(m<11){E[0][1]=-1-E[0][1];back();return[X,'last']}
 const Q=[[1,0,1,-1],[0,1,1,1],[-1,-1,1,0],[-1,1,0,-1]],x=E.map(q=>2*q[1]+1),y=Q.map(r=>r.reduce((s,q,i)=>s+q*x[i],0)),setY=(j,d)=>E.forEach((q,i)=>q[1]+=d*Q[j][i]);
 for(const j of[2,3])if(y[j]%3===0){setY(j,-y[j]/3);back();return[X,'S3']}
 for(const j of[2,3]){const ep=mod(y[j],6)===1?1:-1,k=(y[j]-ep)/6,tau=E[j][0];if(!k&&!tau.length)continue;const a=Math.abs(k),run=(p,q)=>Array.from({length:p-q+1},(_,i)=>p-i);let F=k===0?[]:ep*k>0?run(2*a,a+1):run(2*a-1,a),r=tau;
  for(;;){[F,r]=T(F,r);const g=franklin(F);if(!g)break;F=g}
  const l=F.length,k2=!l?0:(F[0]===2*l?ep:-ep)*l;E[j][0]=r;setY(j,k2-k);back();return[X,'S4']}
 E[0][1]=-1-E[0][1];[E[2][1],E[3][1]]=[E[3][1],E[2][1]];back();return[X,'S5']};
const L=(X,m)=>{X=clone(X);const am=(m-5)/2;let t;
 for(let i=0;i<am;i++){const s=X.f[i]+X.b[i];if(s){[X.f[i],X.b[i]]=X.f[i]?[0,s]:[1,s-1];return[X,'L0']}}
 const every=[...X.H,...X.A.flat()];if(every.length){const u=Math.min(...every),G=X.A.map((a,j)=>a.includes(u)?j:-1).filter(j=>j>=0),a=G.length;
  if(!a){X.H=del(X.H,u);X.A=X.A.map(q=>ins(q,u));return[X,'L1a',u]}if(a===m){X.A=X.A.map(q=>del(q,u));X.H=ins(X.H,u);return[X,'L1b',u]}
  let sh=0;while(mod(a*sh-2*(1-2*X.e),m))sh++;G.forEach(j=>X.A[j]=del(X.A[j],u));G.forEach(j=>{const q=(j+sh)%m;X.A[q]=ins(X.A[q],u)});X.e=1-X.e;return[X,'L1c',u,sh]}
 const de=X.D.includes(1)?1:0,k=X.M.length+X.D.length-de;
 if(!k){t=T(X.D,conj(X.P),x=>x===1);if(!t)return null;X.D=t[0];X.P=conj(t[1]);return[X,'L2']}
 const seq=[...X.M.map(v=>[v,0]),...X.D.filter(v=>v>1).map(v=>[v,1])].sort((a,b)=>b[0]-a[0]||a[1]-b[1]);let I=seq.map((q,i)=>q[1]?i+1:0).filter(Boolean).reverse(),B=conj(seq.map((q,i)=>q[0]-1-I.filter(j=>j>=i+1).length).filter(Boolean)),dl=de;
 const redo=()=>{const Bq=conj(B),v=Array.from({length:k},(_,r)=>(Bq[r]||0)+1+I.filter(j=>j>=r+1).length);X.D=[...v.filter((_,r)=>I.includes(r+1)),...(dl?[1]:[])];X.M=v.filter((_,r)=>!I.includes(r+1))};
 if(t=T(I,X.P,x=>x<=k)){[I,X.P]=t;redo();return[X,'L3',t[2]]}
 t=T(dl?[1]:[],B,x=>x===1);if(!t)return null;dl=t[0].length;B=t[1];redo();return[X,'L4']};
const encode=(l,e,m)=>{const k=l.filter(x=>x===1).length,am=(m-5)/2,X={e,D:[],P:[],M:[],H:[],A:Array.from({length:m},()=>[]),f:Array(am).fill(0),b:Array(am).fill(0)};if(!k)X.P=conj(l);else{X.P=l.filter(x=>x>k);const q=conj(l.filter(x=>x>1&&x<=k));X.M=Array.from({length:k},(_,i)=>(q[i]||0)+1)}return X};
const read=X=>{if(!X.M.length)return conj(X.P);const k=X.M.length;return[...X.P,...conj(X.M.map(x=>x-1).filter(Boolean)),...Array(k).fill(1)]};
const walk=(l,m,log,e=0)=>{let X=encode(l,e,m),n=0;log&&log.push([X,'start']);for(;;){const r=R(X,m);X=r[0];n++;log&&log.push(r);const q=L(X,m);if(!q)return[read(X),n,X.e];X=q[0];n++;log&&log.push(q)}};
const crankCycles=(m,N)=>{const all=parts(N),F={},of={};let steps=0;all.forEach(l=>{of[key(l)]=l;const[r,n]=walk(l,m);F[key(l)]=key(r);steps+=n});const rows=all.filter(l=>mod(crank(l),m)===0).map(l=>{const r=[key(l)];while(r.length<m)r.push(F[r.at(-1)]);return r.map(x=>of[x])});return{F,rows,steps}};
return{mod,sum,key,parts,conj,rank,crank,theta,U,rankCycles,T,code,decode,franklin,R,L,encode,read,walk,crankCycles,COL}})();
