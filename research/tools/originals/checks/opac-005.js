// Checks for the notes of read/opac-005.html (arXiv 2610.28186v1). Run: node research/tools/originals/checks/opac-005.js
'use strict';
let bad=0;const ok=(n,c,x='')=>{if(!c)bad++;console.log((c?'ok   ':'FAIL ')+n+(x!==''?'  '+x:''))};
const mod=(a,m)=>((a%m)+m)%m,C=j=>j*(2*j-1);
const parts=function*(n,mx=n){if(!n){yield[];return}for(let k=Math.min(n,mx);k;k--)for(const q of parts(n-k,k))yield[k,...q]};
const bg=l=>l.reduce((s,a,i)=>s+(a%2?(i%2?-1:1):0),0),W5=[2,1,0,-1,-2];
const cc=l=>{let s=1;l.forEach((a,i)=>{for(let k=0;k<a;k++)s+=W5[mod(k-i,5)]});return s};
// ---- one-variable series in x
const N=160,zero=()=>Array(N).fill(0),mul=(a,b)=>{const c=zero();for(let i=0;i<N;i++)if(a[i])for(let j=0;i+j<N;j++)if(b[j])c[i+j]+=a[i]*b[j];return c},add=(a,b,k=1)=>a.map((v,i)=>v+k*b[i]),sc=(a,k)=>a.map(v=>v*k),sh=(a,d)=>{const c=zero();for(let i=0;i+d<N;i++)if(i+d>=0)c[i+d]=a[i];return c},pol=o=>{const c=zero();for(const k in o)if(+k<N)c[k]+=o[k];return c},div=(a,k)=>{const c=a.slice();for(let i=k;i<N;i++)c[i]+=c[i-k];return c},tim=(a,k)=>add(a,sh(a,k),-1),one=pol({0:1});
const inv=(f,e=1)=>{let c=one;for(let k=1;k<N;k++)if(f(k))for(let i=0;i<e;i++)c=div(c,k);return c},iE=inv(()=>1);
const th=f=>{const c=zero();for(let r=-200;r<=200;r++){const e=f(r);if(e<N)c[e]++}return c};
const phi=k=>th(r=>k*r*r),psi=k=>{const c=zero();for(let r=0;r<200;r++){const e=k*r*(r+1)/2;if(e<N)c[e]++}return c},neg=a=>a.map((v,i)=>i%2?-v:v),min=(a,s=0)=>Math.min(...a.slice(s)),negs=a=>a.map((v,i)=>[i,v]).filter(z=>z[1]<0),eq=(a,b)=>a.every((v,i)=>v===b[i]);
const P=phi(1),M=neg(P),T=psi(2),a=phi(2),b=sc(psi(4),2),A0=phi(4),B0=sc(psi(8),2);
// ---- series in u and q: Map j -> array in q
const Q=90,qz=()=>Array(Q).fill(0),S=s=>{const m=new Map();for(let j=-9;j<=9;j++)if(C(j)<Q){const v=qz();v[C(j)]=1;m.set(s*j,v)}return m};
const mm=(x,y)=>{const m=new Map();for(const[i,v]of x)for(const[j,w]of y){const c=m.get(i+j)||qz();for(let p=0;p<Q;p++)if(v[p])for(let r=0;p+r<Q;r++)if(w[r])c[p+r]+=v[p]*w[r];m.set(i+j,c)}return m};
const mono=(x,j,d,k=1)=>{const m=new Map();for(const[i,v]of x){const c=qz();for(let p=0;p+d<Q;p++)if(p+d>=0)c[p+d]=k*v[p];m.set(i+j,c)}return m},ma=(...L)=>{const m=new Map();for(const x of L)for(const[i,v]of x){const c=m.get(i)||qz();v.forEach((z,p)=>c[p]+=z);m.set(i,c)}return m},pw=(x,n)=>{let r=new Map([[0,(()=>{const v=qz();v[0]=1;return v})()]]);while(n--)r=mm(r,x);return r};
const D=(x,e)=>{const m=new Map();for(const[i,v]of x){const c=v.slice();for(let t=0;t<Math.abs(e);t++)for(let k=2;k<Q;k+=2){if(e<0)for(let p=k;p<Q;p++)c[p]+=c[p-k];else for(let p=Q-1;p>=k;p--)c[p]-=c[p-k]}m.set(i,c)}return m},ng=x=>{const r=[];for(const[i,v]of x)v.forEach((z,p)=>{if(z<0)r.push([i,p,z])});return r},at=(x,j,p)=>(x.get(j)||qz())[p],same=(x,y)=>ng(ma(x,mono(y,0,0,-1))).length+ng(ma(y,mono(x,0,0,-1))).length===0;
const X=S(1),Y=S(-1),Th=k=>mono(mm(pw(X,5-k),pw(Y,k)),k/2-1,0),T0=Th(0),T2=Th(2),T4=Th(4);
// ---- 1. partitions of 5n+4 directly
const K={},NM=6;let sumBG=true,divi=true,pos=true,tot=true;const H={};
const p2=(()=>{const c=mul(iE,iE);return m=>m<0||m%1?0:c[m]})();
for(let n=0;n<=NM;n++)for(const l of parts(5*n+4)){const j=bg(l);if(j!==l.reduce((s,r,i)=>{for(let k=0;k<r;k++)s+=(i+k)%2?-1:1;return s},0))sumBG=false;const o=K[n+','+j]=K[n+','+j]||{};const c=cc(l);o[c]=(o[c]||0)+1}
for(const k in K){const o=K[k],h={},ks=Object.keys(o).map(Number),lo=Math.min(...ks),hi=Math.max(...ks);for(let i=lo;i<=hi;i++)h[i]=(o[i]||0)-(o[i-1]||0)+(h[i-5]||0);for(let i=hi-3;i<=hi;i++)if(h[i])divi=false;if(Object.values(h).some(v=>v<0))pos=false;H[k]=h;const[n,j]=k.split(',').map(Number);if(Object.values(h).reduce((s,v)=>s+v,0)!==p2((5*n+4-C(j))/2)/5)tot=false}
const show=h=>Object.entries(h).filter(z=>z[1]).sort((x,y)=>x[0]-y[0]).map(z=>z[1]+'z^'+z[0]).join(' + '),norm=h=>show(h||{});
ok('BG: checkerboard sum = odd rows with signs, n<=6',sumBG);ok('[5]_z divides K, n<=6',divi);ok('Theorem 1.1, n<=6 (sizes to 34)',pos);ok('(11.2) H(1)=p_j/5',tot);
for(const k of ['0,0','1,1','1,-1','2,-2','2,2','2,0'])console.log('     H['+k+'] = '+norm(H[k]));
let sup=true,rec=true,ref=true;for(let n=0;n<=NM;n++)for(let j=-9;j<=9;j++){const h=H[n+','+j];if(!!h!==(mod(j-n,2)===0&&C(j)<=5*n+4))sup=false;if(h)for(const i in h)if((h[i]||0)!==(h[-i]||0))rec=false;for(const[n2,j2]of[[n+3-2*j,3-j],[n+2*j+2,-2-j]])if(n2<=NM&&norm(H[n2+','+j2])!==norm(h))ref=false}
ok('(11.3) support',sup);ok('(11.1) H(z)=H(1/z)',rec);ok('(11.10) reflections',ref);
// ---- 2. lattice
const q5=v=>v.reduce((s,x,i)=>s+x*x-x*v[(i+1)%5],0),Lf=v=>v.reduce((s,x,i)=>s+i*x,0),rho=v=>[v[4],v[0],v[1],v[2],v[3]],Tm=v=>[v[0],v[1]+v[4],v[2]+v[4],v[3],-v[4]],kk=v=>v.filter((x,i)=>mod(x+v[(i+1)%5],2)===0?false:true).length;
const ch=v=>[v[0]+v[4],-v[0]+v[1]+v[4],-v[1]+v[2],-v[2]+v[3]-v[4],-v[3]-v[4]],kc=v=>ch(v).filter((c,r)=>mod(c+r,2)).length;
const QM=12,bound=Math.floor(.2+2*Math.sqrt(QM/5)),Aq=[],R=7;let bb=0;for(let i=-R;i<=R;i++)for(let j=-R;j<=R;j++)for(let k=-R;k<=R;k++)for(let l=-R;l<=R;l++){const v=[i,j,k,l,1-i-j-k-l];if(Math.abs(v[4])>R)continue;const w=q5(v);if(w<=60){Aq.push(v);if(v.some(x=>Math.abs(x-.2)>2*Math.sqrt(w/5)+1e-9))bb++}}
ok('coordinate bound (2.18)',!bb,Aq.length+' vectors');ok('k = negative quotient signs = odd edge sums',Aq.every(v=>kk(v)===kc(v)&&[0,2,4].includes(kk(v))));
ok('core size 5Q-1',Aq.every(v=>{const c=ch(v);return 2.5*c.reduce((s,x)=>s+x*x,0)+c.reduce((s,x,r)=>s+r*x,0)===5*q5(v)-1&&1+c[1]+c[2]-2*c[4]===Lf(v)}));
ok('rotation',Aq.every(v=>q5(rho(v))===q5(v)&&Lf(rho(v))===Lf(v)+1-5*v[4]&&kk(rho(v))===kk(v)));ok('involution T',Aq.every(v=>q5(Tm(v))===q5(v)+v[4]&&Lf(rho(Tm(v)))===Lf(rho(v))+5*v[4]));
// Omega/[5] up to q^QM through pairs
const thk=[T0,,T2,,T4],lat=(e,qm,filter=()=>1)=>{const o=new Map();for(const v of Aq){if(v[4]<=0||q5(v)>qm||!filter(v))continue;const s=v[4],B=D(ma(thk[kk(v)],mono(thk[kk(Tm(v))],0,s,-1)),e);for(let w=0;w<s;w++){const z=Lf(rho(v))+5*w;for(const[j,c]of B)for(let p=0;p+q5(v)<=qm;p++)if(c[p]){const k=(p+q5(v))+','+j+','+z;o.set(k,(o.get(k)||0)+c[p])}}}return o};
const o10=lat(0,QM),o9=lat(-1,QM),o0=lat(-10,7);
ok('[q^7 u^0 z^0] Omega/[5] = -4',o10.get('7,0,0')===-4);const n10=[...o10].filter(z=>z[1]<0).map(z=>z[0].split(',').map(Number)).sort((x,y)=>x[0]-y[0]);console.log('     negative at M=10 to q^12:',n10.length,'first degree',n10[0]);
ok('M=9 nonnegative to q^12',[...o9.values()].every(v=>v>=0));
let mat=true;for(const[k,v]of o0){const[p,j,z]=k.split(',').map(Number);if(((H[(p-1)+','+j]||{})[z]||0)!==v)mat=false}ok('lattice formula = direct count, n<=6',mat);
{const r={};for(const[k,v]of o9){const[p,j,z]=k.split(',').map(Number);if(p===7&&!j)r[z]=v}console.log('     P7/[5] = '+show(r));const f={};for(const z in r)for(let i=0;i<5;i++)f[+z+i-2]=(f[+z+i-2]||0)+r[z];console.log('     centred P7 near 0:',f[-1],f[0],f[1])}
// ---- 3. kernels
const Fk=(l,t)=>D(ma(mono(pw(Y,2),1,0),mono(pw(X,2),0,2*t+1,-1)),-l);
let f2=true;for(let l=2;l<6;l++)for(let t=0;t<7;t++)if(ng(Fk(l,t)).length)f2=false;ok('Prop 3.1 l=2..5,t<7',f2);
ok('[u q^2]F_{l,0}=l-2',[0,1,2,3,4].every(l=>at(Fk(l,0),1,2)===l-2));
{const n=ng(Fk(1,0));ok('(5.1) negatives of F_{1,0}',n.every(([j,p,z])=>mod(j,2)&&p===j*j-j+2&&z===-1)&&n.length>=8,n.length+' found');ok('F_{1,t}, t=1..6',[1,2,3,4,5,6].every(t=>!ng(Fk(1,t)).length));ok('F_{0,t} has negatives',[0,1,2,3].every(t=>ng(Fk(0,t)).length));
 ok('eq (5.4): -2 at u^0 q^{1+2t+4r^2} for r large',[0,1,2].every(t=>[3,4].every(r=>1+2*t+4*r*r>=Q||at(Fk(0,t),0,1+2*t+4*r*r)===-2)))}
{const F=Fk(4,2);let s=true;for(let j=-5;j<=5;j++)for(let p=0;p<Q;p++){const e=j*j-j+(mod(j,2)?0:1);if((at(F,j,p)>0)!==(p>=e&&mod(p-e,2)===0))s=false}ok('Cor 3.2 support, t=2',s)}
ok('Prop 5.2 S S~ F_{1,t}>=0',[0,1,2,3].every(t=>!ng(mm(mm(X,Y),Fk(1,t))).length));
// strict partitions
{const st=new Map();for(let n=0;n<=24;n++)for(const l of parts(n))if(new Set(l).size===l.length){const k=bg(l)+','+n;st.set(k,(st.get(k)||0)+1)}const s=D(X,-1);let g=true;for(let j=-5;j<=5;j++)for(let n=0;n<=24;n++)if((st.get(j+','+n)||0)!==at(s,j,n))g=false;ok('strict partitions = S/D',g);const P1=D(X,-2);const al=new Map();for(let n=0;n<=22;n++)for(const l of parts(n)){const k=bg(l)+','+n;al.set(k,(al.get(k)||0)+1)}g=true;for(let j=-5;j<=5;j++)for(let n=0;n<=22;n++)if((al.get(j+','+n)||0)!==at(P1,j,n))g=false;ok('all partitions = S/D^2',g)}
// ---- 4. local kernels
const A=D(ma(T0,mono(T2,0,1,-1)),-1),Ap=D(ma(T2,mono(T0,0,1,-1)),-1),Bk=D(ma(T2,mono(T4,0,1,-1)),-1),Ck=D(ma(T4,mono(T2,0,1,-1)),-1),Ek=D(ma(T2,mono(T2,0,2,-1)),-1);
ok('B,C,E>=0',![Bk,Ck,Ek].some(x=>ng(x).length));ok('A, A\' have negatives',ng(A).length&&ng(Ap).length,JSON.stringify([ng(A).slice(0,3),ng(Ap).slice(0,3)]));ok('[u^-1 q^2]A=-1',at(A,-1,2)===-1);
ok('(6.1) first',!ng(ma(Bk,mono(A,0,3))).length);ok('(6.1) second',!ng(ma(Ck,mono(Ap,0,3))).length);ok('(6.1) third',!ng(ma(Ap,mono(Ek,0,6,2))).length);
ok('[u^0 q^6]A\' = -2',at(Ap,0,6)===-2);{const n=ma(T2,mono(T0,0,1,-1));console.log('     numerator u^0 q^0,2,4,6:',[0,2,4,6].map(p=>at(n,0,p)).join(' '))}
console.log('     needed? B+q^3A with q^1,q^2:',[1,2].map(d=>ng(ma(Bk,mono(A,0,d))).length).join(' '),' C+q^dA\':',[1,2].map(d=>ng(ma(Ck,mono(Ap,0,d))).length).join(' '));
ok('Lemma 6.2',[1,2].every(h=>[Ek,Bk,Ck].every(x=>{let y=x;for(let r=0;r<2;r++){y=ma(y,mono(y,0,10*h,-1));if(ng(y).length)return false}return true})));
ok('theta coefficients',at(T2,0,6)===12&&at(T4,0,5)===12&&at(T0,0,3)===0&&at(T2,0,2)===6&&at(T2,0,0)===1);
// ---- 5. allocation
{const vp=(x,y,s=1)=>x.map((v,i)=>v+s*y[i]),w0=[0,-2,0,1,1],w1=[1,0,-2,0,1],v0=[1,-1,-1,1,0],Z=v=>Lf(rho(v)),par=v=>v.map(x=>mod(x,2)).join(''),used=new Map();let g=true,cl=0,cnt=0,ex=0;const O=Aq.filter(v=>v[4]===1);
 ok('displacements',O.every(v=>q5(vp(v,w0))-q5(v)===6-5*v[1]&&Z(vp(v,w0))===Z(v)&&q5(vp(v,w1))-q5(v)===6-5*v[2]&&Z(vp(v,w1))===Z(v)-5&&q5(vp(v,v0,-1))-q5(v)===7-5*(v[0]+v[3])&&Z(vp(v,v0,-1))===Z(v)));
 for(const v of O){const e=[kk(v),kk(Tm(v))].sort().join();const isE=e==='0,2',p=par(v);if(isE!==(p==='11111'||p==='10011'))g=false;if(!isE)continue;ex++;let t;if(p==='11111')t=v[1]>=1?[[vp(v,w0),0,'11100']]:v[2]>=1?[[vp(v,w1),1,'01110']]:[[vp(v,v0,-1),0,'00001']];else t=v[1]+v[2]<=-2?[[vp(v,v0,-1),0,'01101']]:[[vp(v,w0),0,'10000'],[vp(v,w1),1,'00010']];for(const[c,s,pp]of t){cnt++;if(par(c)!==pp||q5(c)<1||Z(c)+5*s!==Z(v))g=false;const k=c+'|'+s;if(used.has(k))cl++;used.set(k,1)}}ok('six target classes: parities, Z, no slot used twice',g&&!cl,ex+' exceptional slots, '+cnt+' targets');
 const e1=[1,2,-2,-1,1];ok('example (1,2,-2,-1,1)',q5(e1)===11&&Z(e1)===-5&&q5(vp(e1,w0))===7&&q5(vp(e1,w1))===27&&Z(vp(e1,w1))===-10);ok('example (1,-1,-1,1,1)',q5([1,-1,-1,1,1])===4&&kk([1,-1,-1,1,1])===0&&kk(Tm([1,-1,-1,1,1]))===2);
 const L=Aq.filter(v=>v[4]>0&&q5(v)<=7).flatMap(v=>[...Array(v[4]).keys()].filter(s=>Z(v)+5*s===0).map(s=>v.join()+' v='+s+' Q='+q5(v)+' k='+kk(v)+','+kk(Tm(v))));console.log('     slots for q^7 z^0: '+L.join('  '))}
// ---- 6. theta tables
{let g=true;const f=C;for(const d of[4,5])for(let k=0;k<=4;k+=2)for(let z=0;z<400;z++){const j=Array.from({length:d},()=>Math.floor(Math.random()*9)-4),s=j.map((_,i)=>i<k?-1:1),J=w=>k/2-1+w.reduce((x,v,i)=>x+s[i]*v,0),NN=w=>w.reduce((x,v)=>x+f(v),0),J0=J(j),h=Math.floor(Math.random()*5)-2,m1=j.map((v,i)=>(1+s[i])/2-v),m2=j.map((v,i)=>(1-s[i])/2-v),m3=j.map((v,i)=>v+h*s[i]);if(J(m1)!==d-2-J0||NN(m1)-NN(j)!==d-2-2*J0||J(m2)!==-2-J0||NN(m2)-NN(j)!==2*J0+2||J(m3)!==J0+d*h||NN(m3)-NN(j)!==2*d*h*h+(4*J0+4-d)*h)g=false}ok('Lemma 7.1 table (random tuples)',g);
 const inq=(x,j)=>(x.get(j)||qz()),fromx=(y,d)=>{const c=qz();y.forEach((v,i)=>{if(2*i+d<Q)c[2*i+d]+=v});return c},U=[mono(pw(X,4),-1,0),mm(pw(X,2),pw(Y,2)),mono(pw(Y,4),1,0)],T3=mul(T,mul(T,T)),hP=sc(add(mul(P,mul(P,P)),mul(M,mul(M,M))),.5),hM=sc(add(mul(P,mul(P,P)),mul(M,mul(M,M)),-1),.5),PT=mul(P,mul(T,T));
 ok('(7.2) quartic table',[[0,0,sc(T3,4),1],[0,1,mul(mul(P,P),T),0],[0,2,sc(T3,4),1],[1,0,hM,0],[1,1,sc(PT,2),1],[1,2,hP,0],[-1,0,hP,0],[-1,1,sc(PT,2),1],[-1,2,hM,0]].every(([s,u,y,d])=>eq(inq(U[u],s),fromx(y,d))));
 const Rr=[D(ma(mono(U[1],0,0),mono(U[1],0,6,2),mono(U[1],0,8,-2),mono(U[0],0,1,-1)),-1),D(ma(U[1],mono(U[1],0,4,-1),mono(U[0],0,3),mono(U[2],0,1,-1)),-1),D(ma(U[2],mono(U[1],0,3),mono(U[1],0,1,-1),mono(U[0],0,4,-1)),-1)];
 const m4=j=>mod(j,4);ok('(8.8) negatives of R',ng(Rr[0]).every(([j,p,z])=>m4(j)===3&&2*p===j*j+9&&z===-2)&&ng(Rr[0]).length>=4,ng(Rr[0]).length+' found');
 ok('negatives of R1',ng(Rr[1]).every(([j,p,z])=>j%2===0&&2*p===j*j+12&&z===-1)&&ng(Rr[1]).length>=6,ng(Rr[1]).length+' found');
 ok('(10.5) negatives of R2',ng(Rr[2]).every(([j,p,z])=>m4(j)===1?2*p===j*j+3&&z===-1:m4(j)===3&&2*p===j*j+15&&z===-2),ng(Rr[2]).length+' found')}
// ---- 7. scalar series
const Ls=add(b,a,-1),Ks=add(a,sh(b,1),-1),V=add(mul(Ks,iE),pol({1:1})),G=mul(Ls,iE),Q3=inv(k=>k>2),Q2=inv(k=>k>1);
ok('V',V[0]===1&&V[1]===0&&V[3]===1&&min(V)>=0&&min(V,2)>=1,V.slice(0,9).join(' '));ok('G',G.slice(0,8).join()==='1,1,0,1,3,3,5,7'&&min(add(G,mul(add(one,pol({1:1})),Q3),-1))>=0,G.slice(0,12).join(' '));ok('(7.7) Q3 bound',Q3.every((v,n)=>n<6||v>=Math.floor(n/2)-1));
{const g=zero();for(let n=0;n<N;n++)g[n]=Q2[n]-(n?Q2[n-1]:0);ok('(5.3) (1-x)^2/E',negs(g).length===1&&g[1]===-1,g.slice(0,12).join(' '))}
const P2=mul(P,P),T2x=mul(T,T),P3=mul(P2,P),M3=mul(M,mul(M,M)),lin=o=>pol(o),PTT=mul(P,T2x),Pab=mul(P,mul(a,b));
ok('duplications',eq(P2,add(mul(a,a),sh(mul(b,b),1)))&&eq(T2x,sc(mul(a,b),.5))&&eq(P,add(A0,sh(B0,1)))&&eq(mul(a,a),add(mul(A0,A0),sh(mul(B0,B0),2)))&&eq(mul(b,b),sc(mul(A0,B0),2)));
const c8=lin({0:1,3:2,4:-2}),fe=mul(mul(T,add(mul(c8,P2),sh(T2x,1),-4)),iE),fp=mul(add(sc(mul(c8,PTT),2),sc(add(P3,M3,-1),.5),-1),iE),fm=mul(add(sc(mul(c8,PTT),2),sc(add(P3,M3),.5),-1),iE);
ok('Lemma 8.2',min(fe)>=0&&fe[1]===1&&min(fe,2)>=2&&min(fp)>=0&&negs(fm).join()==='2,-2','fe '+fe.slice(0,8).join(' ')+' | f+ '+fp.slice(0,6).join(' ')+' | f- '+fm.slice(0,6).join(' '));
const iE2=inv(k=>k>1),R0=mul(mul(T,add(mul(lin({0:1,1:1}),P2),sh(T2x,1),-4)),iE2),K2=add(A0,sh(B0,2),-1),L2=add(B0,A0,-1),mP=mul(lin({0:1,1:-1}),Pab),gp=mul(add(add(mul(a,mul(K2,Ls)),sh(mul(b,mul(L2,Ks)),1)),sh(mP,1)),iE),gm=mul(add(add(sh(mul(a,mul(L2,Ls)),1),mul(b,mul(K2,Ks))),sh(mP,1)),iE);
ok('Lemma 9.4: R0',negs(R0).join()==='3,-1',R0.slice(0,10).join(' '));ok('Lemma 9.5: g+,g-',min(gp)>=1&&min(gm)>=1&&gm[4]>=3,'g+ '+gp.slice(0,8).join(' ')+' | g- '+gm.slice(0,8).join(' '));
ok('g+- before splitting = factored form',[[gp,-1],[gm,1]].every(([g,e])=>eq(g,mul(sc(add(add(mul(lin({0:4,2:-4}),PTT),mul(lin({0:-1,1:1}),P3)),mul(lin({0:1,1:1}),M3),e),.5),iE))));
const g10=mul(mul(lin({0:1,1:-1}),mul(T,add(sc(mul(lin({0:1,1:1}),T2x),4),P2,-1))),iE),hPx=sc(add(P3,M3),.5),hMx=sc(add(P3,M3,-1),.5),Fp=mul(add(add(hPx,sh(mP,1),-1),sh(hMx,2),-1),iE),Fm=mul(add(add(hMx,sh(mP,1),-1),sh(hPx,2),-1),iE);
ok('Lemma 10.2',g10[0]===3&&g10[1]===0&&min(g10)>=0&&min(g10,2)>=2&&negs(Fp).join()==='1,-1'&&negs(Fm).join()==='4,-2','g '+g10.slice(0,8).join(' ')+' | F+ '+Fp.slice(0,7).join(' ')+' | F- '+Fm.slice(0,8).join(' '));
{const Hp=mul(A0,add(a,sh(b,2))),Hm=mul(B0,add(a,sh(b,2)));ok('H+ small',[0,1,2,3].map(k=>Hp[2*k]).join()==='1,4,2,10'&&Hp.every((v,i)=>i%2?v===0:v<=8*Math.floor(Math.sqrt(i/4))+4));ok('H- small',[0,1,2,3].map(k=>Hm[2*k]).join()==='2,8,0,4'&&Hm.every((v,i)=>i%2?v===0:v<=8*Math.floor(Math.sqrt(i/4))+8))}
{const p=lin({0:3,3:8,4:-4,5:-4}),F=div(div(div(p,2),3),4),ar=[3,0,3,11,2,7,13,14,8,21,15,24],br=[18,27,21,30,24,33,27,36,30,39,33,42];ok('(10.14)',F.every((v,n)=>{const r=n%12,m=(n-r)/12;return v===ar[r]+br[r]*m+9*m*(m-1)}));const w=mul(mul(mul(p,lin({0:1,2:1,4:1,6:1,8:1,10:1})),lin({0:1,3:1,6:1,9:1})),lin({0:1,4:1,8:1}));ok('A_r,B_r,C_r',w.slice(0,33).join()==='3,0,3,11,2,7,13,14,8,21,15,24,12,27,15,8,20,19,1,8,14,-3,3,-6,3,-9,0,-1,-4,-8,4,-4,-4')}
// ---- 8. Appendix A
{const sq=k=>mul(tim(one,k),tim(one,k)),t=m=>sh(sq(2*m),2*m*(m-1)),Lst=add(add(t(1),t(2)),t(4)),Ps=add(lin({0:1,2:8}),sh(mul(Lst,Lst),1)),Qq=div(div(div(Ps,2),2),3),c=[[1,27,79,157,267,403,564,746,965,1211,1483,1773,2099],[1,20,67,142,244,375,525,706,917,1156,1413,1700,2019],[10,50,116,206,324,471,643,840,1070,1326,1604,1906,2244],[-1,24,75,158,267,401,556,748,967,1212,1475,1774,2101],[20,66,140,242,371,529,706,914,1152,1418,1702,2016,2362],[13,52,115,206,326,471,641,844,1073,1324,1599,1910,2245]],al=[2453,2362,2606,2453,2732,2606],be=[379,370,388,379,397,388];ok('(A.4) table',Qq.every((v,n)=>{const r=n%6,k=(n-r)/6;if(k<13)return v===c[r][k];const m=k-13;return v===al[r]+be[r]*m+27*m*(m-1)/2}));ok('(9.11)',negs(Qq).join()==='3,-1'&&min(Qq,4)>=2);
 const P0=mul(sq(2),add(sq(2),sh(sq(4),4))),Pt=mul(sq(4),add(sq(2),sh(sq(4),4))),Pd=mul(sq(2),add(sh(sq(3),2),sh(sq(5),8))),x1=o=>tim(lin(o),1),Ni={H1:add(P0,x1({1:2,2:4})),H0:add(P0,x1({1:4,2:2})),I:add(Pt,x1({0:2,1:4})),J0:add(Pd,x1({0:1,3:2})),H:add(add(sh(Pt,1),sc(Pd,2)),x1({0:2,3:4}))},d={H1:'1 3 2 1 9 6 5 11 8 5 15 10 10 18 14 12 22 16',H0:'1 5 0 3 9 6 5 13 6 7 15 10 10 20 12 14 22 16',I:'3 5 2 7 6 5 11 12 7 15 10 7 16 13 11 22 16 16',J0:'1 0 2 4 1 2 3 3 5 7 4 7 8 4 6 10 5 8',H:'2 1 5 8 3 4 5 9 12 13 11 12 11 10 9 17 14 14'},ta={H1:[16,24,20,18,28,22,6],H0:[16,26,18,20,28,22,6],I:[24,20,18,28,22,22,6],J0:[12,8,9,14,9,11,3],H:[22,20,16,26,22,20,6]};
 for(const k in Ni){const y=div(div(div(Ni[k],1),2),3),dd=d[k].split(' ').map(Number);ok('(A.6) '+k,y.every((v,n)=>n<18?v===dd[n]:v===ta[k][n%6]+ta[k][6]*((n-n%6)/6-3)))}
 const Vv=mul(inv(k=>k>2&&k%2===1),inv(k=>k%4===2,2));let g1=true,g2=true,ex=[];for(let m=1;m<=8;m++)for(let n=m;n<=8;n++){const v=min(mul(Vv,mul(t(m),t(n))));if(v<0)ex.push(m+','+n);if(v<0&&[m,n].some(i=>![1,2,4].includes(i)))g1=false}ok('Lemma 9.4 proof: t_m t_n absorbed outside {1,2,4}',g1,'pairs with negatives: '+ex.join(' '));
 const neg2=[];for(let d=2;d<=16;d+=2)for(let e=2;e<=d;e+=2){if(min(mul(mul(sq(d),sq(e)),iE))<0)neg2.push(d+','+e)}ok('(9.12) even squares, max>=6',neg2.every(z=>+z.split(',')[0]<6),'negative pairs: '+neg2.join(' '));const neg3=[];for(let d=3;d<=15;d+=2)for(let e=2;e<=16;e+=2)if(min(mul(mul(sq(d),sq(e)),iE))<0)neg3.push(d+','+e);ok('odd/even squares: only (3,2),(5,2) may fail',neg3.every(z=>z==='3,2'||z==='5,2'),neg3.join(' '))}
// ---- 9. Frobenius
{const eta=[0,1,1,0,-2];let g=true;for(let n=0;n<=16;n++)for(const l of parts(n)){const co=Array.from({length:l[0]||0},(_,k)=>l.filter(r=>r>k).length);let B=0,c=1;for(let i=0;i<l.length&&l[i]>=i+1;i++){const x=l[i]-i-1,y=co[i]-i-1;B+=(x%2?0:1)-(y%2?1:0);c+=eta[x%5]-eta[mod(-y-1,5)]}if(B!==bg(l)||c!==cc(l))g=false}ok('Frobenius BG and crank, sizes to 16',g)}
// ---- 10. finite differences, nine-colour convolution
{const oN=lat(-10,12),HH=(n,j,z)=>oN.get((n+1)+','+j+','+z)||0,bin=(r,v)=>{let c=1;for(let i=0;i<v;i++)c=c*(r-i)/(i+1);return c};let g=true,ten=null;for(let n=0;n<=11;n++)for(let j=-5;j<=5;j++)for(let z=-22;z<=22;z++){for(const d of[1,2,3])for(let r=0;r<=9;r++){let s=0;for(let v=0;v<=r;v++)s+=(v%2?-1:1)*bin(r,v)*HH(n-2*d*v,j,z);if(s<0)g=false}let s=0;for(let v=0;v<=10;v++)s+=(v%2?-1:1)*bin(10,v)*HH(n-2*v,j,z);if(s<0&&!ten)ten=[n,j,z,s]}ok('(11.14) differences to order 9',g,'order 10 first fails at '+ten)}
// ---- 11. allocations in Sections 8, 9, 10; symmetry maps
{const J=[-1,0,1];let g8=true,g9=true,g10a=true;for(const j of J){const u8=new Map(),u9=new Map(),u1=new Map(),put=(m,k,c)=>m.set(k,(m.get(k)||0)+c);for(let h=-12;h<=12;h++){
 {const s=4*h-1,src=C(j-s)+(s*s+9)/2;if(h===0&&j===-1){for(const[t,e]of[[0,2],[-2,2]]){if(C(j-t)+t*t/2+e!==src||fe[e/2]!==1)g8=false;put(u8,t+','+e,1)}}else{const t=h<=0?4*h:4*h-2,e=h<=0?6+4*j-20*h:20*h-2-4*j;if(C(j-t)+t*t/2+e!==src||e/2<2)g8=false;put(u8,t+','+e,2)}}
 {const src=C(j-2*h)+2*h*h+6;let t=h<=0?2*h+1:2*h-1,e=h<=0?2+4*j-10*h:4-4*j+10*h;if(j===-1&&h===0){t=-1;e=8}if(C(j-t)+(t*t+1)/2+e!==src||e<0)g9=false;put(u9,t+','+e,1)}
 for(const[s,mu,k]of[[4*h+1,1,3],[4*h-1,2,15]]){const src=C(j-s)+(s*s+k)/2,t=k===3?(h>=0?4*h:4*h+2):(h<=0?4*h:4*h-2),e=k===3?(h>=0?4-4*j+20*h:4*j-8-20*h):(h<=0?4*j+8-20*h:20*h-4*j);if(C(j-t)+t*t/2+1+e!==src||!(e===0||e>=4))g10a=false;put(u1,t+','+e,mu)}}
 for(const[k,c]of u8){const e=+k.split(',')[1];if(e/2<N&&c>fe[e/2])g8=false}for(const[k,c]of u9){const[t,e]=k.split(',').map(Number);if(e/2<N&&c>(mod(t,4)===1?gp:gm)[e/2])g9=false}for(const[k,c]of u1){const e=+k.split(',')[1];if(e/2<N&&c>g10[e/2])g10a=false}}
 ok('allocation Section 8',g8);ok('allocation (9.18)',g9);ok('allocation (10.15)',g10a);
 const beta=l=>new Set(Array.from({length:60},(_,i)=>(l[i]||0)-i-1)),back=(B,off)=>[...B].sort((x,y)=>y-x).map((b,i)=>b+i+1).filter(v=>v>0),w=[x=>mod(x,2)?x+5:x-5,x=>mod(x,2)?x-5:x+5];let gw=true;for(let n=0;n<=12;n++)for(const l of parts(n))[0,1].forEach(i=>{const m=back([...beta(l)].map(w[i])).slice(0,40);while(m.length&&m[m.length-1]<=0)m.pop();const ml=[...beta(l)].map(w[i]).sort((x,y)=>y-x).slice(0,45).map((b,k)=>b+k+1).filter(v=>v>0);if(bg(ml)!==(i?-2-bg(l):3-bg(l))||cc(ml)!==cc(l)||ml.reduce((x,y)=>x+y,0)-n!==C(i?-2-bg(l):3-bg(l))-C(bg(l)))gw=false});ok("Fayers maps w0, w1: BG, crank, size",gw)}
console.log(bad?bad+' FAILED':'all passed');
