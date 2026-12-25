// Checks for the page on Tang's paper: node research/tools/originals/checks/stanley-17.js
// Every formula that a picture or a note uses is tested on small cases, with the functions of the picture file itself.
const fs=require('fs'),path=require('path');global.window={};new Function('window','W',fs.readFileSync(path.join(__dirname,'../../../../assets/papers/stanley-17-viz.js'),'utf8'))(window,{widget(){},clip(){}});const S=window.STANLEY17,{all,span,sum}=S;
let bad=0,ok=0;const T=(c,m)=>{c?ok++:(bad++,bad<20&&console.log('BAD',m))};const near=(a,b)=>Math.abs(a-b)<1e-7*Math.max(1,Math.abs(a),Math.abs(b));
// general factorised matrix
const factor=(n,seed)=>{const w=S.source(n-1),h=w.length/2;let q=seed;const nx=()=>{q=(q*48271)%2147483647;return 1+q%4};const u=span(h).map(nx),l=span(h).map(nx),t=span(n).map(nx);
 let A=S.eye(n);for(let p=0;p<h;p++){const i=Math.abs(w[p][0]);const M=S.eye(n);M[i-1][i]=u[p];A=S.mul(A,M)}A=A.map(r=>r.map((v,j)=>v*t[j]));for(let p=0;p<h;p++){const i=Math.abs(w[h+p][0]);const M=S.eye(n);M[i][i-1]=l[p];A=S.mul(A,M)}
 // coordinates
 const X=Array(2*h);for(let p=0;p<2*h;p++){const [L]=w[p],i=Math.abs(L);let z=p;do z=(z+1)%(2*h);while(Math.abs(w[z][0])!==i);const a=w[p][0]>0,b=w[z][0]>0;X[p]=a&&b?u[z]/u[p]:a&&!b?t[i-1]/t[i]/(u[p]*l[z-h]):!a&&!b?l[p-h]/l[z-h]:l[p-h]*u[z]}
 const outer=span(2*h).filter(p=>{if(w[p][0]>0)return false;const i=Math.abs(w[p][0]);let z=p;do z=(z+1)%(2*h);while(Math.abs(w[z][0])!==i);return w[z][0]>0});return{A,X,w,outer,u,l,t}};
{// Theorem 1.1, (1.2), (3.3), Lemma 4.2
 for(const n of [2,3,4,5])for(let s=1;s<6;s++){const f=factor(n,s*77+n),m=S.minors(f.A);T(m.every(x=>x[2]>0),'minors '+n);for(const l of S.parts(n))T(near(S.spectral(l,f.A),S.spectral(l,S.evalWord(n,f.w,f.X))),'coords '+n+l);T(f.outer.length===n-1,'outer')
  if(n<5)for(const l of S.parts(n))T(S.imm(S.phi(l),f.A)>=0,'imm')}
 // (1.2)
 for(const n of [2,3,4,5])for(const mu of S.parts(n)){const J=S.eye(n).map(r=>r.map(()=>0));let o=0;for(const k of mu){for(let i=0;i<k;i++)for(let j=0;j<k;j++)J[o+i][o+j]=1;o+=k}for(const l of S.parts(n)){const v=S.imm(S.phi(l),J),w=l.join()===mu.join()?mu.reduce((a,k)=>a*all(k).reduce((x,y)=>x*y,1),1):0;T(near(v,w),'J '+l+' '+mu+' '+v)}}
 // Stembridge bound chi, and kostka expansion
 // 4.11
 for(const n of [2,3,4,5]){const N=2*n-1;const x=all(n-1).map(i=>.3+i*.7),y=all(n-1).map(i=>1.9/i);const d=Array(n+1).fill(1),b=[];for(let i=n-1;i>=1;i--){b[i]=y[i-1]*(d[i+1]??1);d[i]=x[i-1]*b[i]}d[n]=1;
  const U=S.eye(n),D=S.eye(n),Lo=S.eye(n);for(let i=1;i<n;i++){U[i-1][i]=1;Lo[i][i-1]=y[i-1]}for(let i=1;i<=n;i++)D[i-1][i-1]=d[i];const M=S.mul(S.mul(U,D),Lo);
  // word
  let P=S.eye(n);for(let i=n-1;i>=1;i--)P=S.mul(S.mul(P,S.Smat(n,i)),S.Hm(n,i,x[i-1]));for(let i=1;i<n;i++)P=S.mul(S.mul(P,S.Smat(n,-i)),S.Hm(n,i,y[i-1]));
  const e1=S.charE(M),e2=S.charE(P);e1.forEach((v,i)=>T(near(v,e2[i]),'terminal '+n+' '+v+' '+e2[i]));
  T(M.flat().every((v,k)=>near(v,P.flat()[k])),'equal matrices? '+n+JSON.stringify(M)+JSON.stringify(P));
  const G=S.rot(n,0),wt=[];for(let i=1;i<=n;i++){wt.push(d[i]);if(i<n)wt.push(b[i])}all(n).forEach(k=>T(near(sum(S.indep(G,k).map(s=>s.reduce((p,i)=>p*wt[i],1))),e1[k-1]),'indep'))}
}
{// Lemmas 7.1, 7.2, 7.3
 for(const n of [2,3,4,5]){const om=S.omega(n),r=n-1;for(let t=0;t<r*(n+2);t++){const G=S.rot(n,t),H=S.rot(n,t+1),i=t%r,a=G.ev[i];const p=S.plus(G.B[i],G.D[i],-1);const act=(F)=>{let o=new Map();for(const [k,v] of F){const e=k.split(',').map(Number),z=om(p,e);// (1+X^p)^z
    if(z>=0){let q=S.mono(e,v);for(let c=0;c<z;c++)q=S.padd(q,S.pshift(q,p));o=S.padd(o,q)}else o.neg=1,o=S.padd(o,new Map([['neg'+k,v]]))}return o};
   for(let k=1;k<=n;k++){// multiply by common denominators: compare numerically instead
    const X=G.names.map((_,j)=>.5+((j*37+11)%17)/7),ev=(F)=>sum([...F].map(([k2,v])=>v*k2.split(',').reduce((q,e,j)=>q*X[j]**+e,1))),lhs=ev(S.Ek(G,k)),pv=p.reduce((q,e,j)=>q*X[j]**e,1),rhs=sum([...S.Ek(H,k)].map(([k2,v])=>{const e=k2.split(',').map(Number);return v*e.reduce((q,x,j)=>q*X[j]**x,1)*(1+pv)**om(p,e)}));T(near(lhs,rhs),'rot '+n+' '+t+' '+k)}
   // (7.1)
   const V=G.vec,nm=G.names,ph=span(r).map(i2=>i2+r*G.ev[i2]);for(let x=0;x<V.length;x++)for(let y=0;y<V.length;y++){const A=nm[x],B=nm[y],i1=+A.slice(1),j1=+B.slice(1);if(A[0]==='B'&&B[0]==='D')T(om(V[x],V[y])===(i1===j1?1:j1===i1+1?-1:0),'71');if(A[0]==='D'&&B[0]==='D')T(om(V[x],V[y])===0,'71');if(A[0]==='B'&&B[0]==='B'&&i1>j1)T(om(V[x],V[y])===(i1===j1+1&&ph[j1-1]>ph[i1-1]?1:0),'71bb')}
   T(S.psame(S.Ek(G,n),S.mono(G.D.reduce((q,v)=>S.plus(q,v),Array(2*n-1).fill(0)))),'En');}
 // the coefficient of anchors: only lambda; positivity
 }
 // labels: every label in simplex that survives n+1 periods is pure dominant
 for(const n of [2,3,4]){const N=2*n-1,L=[];const go=(i,left,a)=>{if(i===N-1){L.push([...a,left]);return}for(let z=0;z<=left;z++)go(i+1,left-z,[...a,z])};go(0,n,[]);let live=0;for(const l0 of L){let nu=span(n).map(i=>l0[2*i]),ka=span(n-1).map(i=>l0[2*i+1]),alive=true;for(let t=0;t<(n-1)*(n+1)&&alive;t++){const i=t%(n-1),G=S.rot(n,t),om=S.omega(n);let m=Array(N).fill(0);nu.forEach((v,j)=>m=S.plus(m,G.D[j],v));ka.forEach((v,j)=>m=S.plus(m,G.B[j],v));const p=S.plus(G.B[i],G.D[i],-1),ep=Math.max(0,-om(p,m)),k0=ka[i];ka[i]+=ep;nu[i]+=k0;nu[i+1]-=ka[i];
    // check against T_p
    const H=S.rot(n,t+1);let m2=Array(N).fill(0);nu.forEach((v,j)=>m2=S.plus(m2,H.D[j],v));ka.forEach((v,j)=>m2=S.plus(m2,H.B[j],v));T(m2.join()===S.plus(m,p,ep).join(),'label rule');if([...nu,...ka].some(x=>x<0))alive=false}
   const dom=l0.every((v,i)=>i%2===0||v===0)&&span(n-1).every(i=>l0[2*i]>=l0[2*i+2]);T(alive===dom,'labels '+n+' '+l0);live+=alive}console.log('n',n,'labels',L.length,'survive',live,'partitions',S.parts(n).length)}
 // lemma 7.3 inequalities
 for(const n of [2,3,4]){const l=n+1,r=n-1,th=span(r).map(i=>(i+1)/(r+1)),dom=S.parts(n).map(p=>[...p,...Array(n-p.length).fill(0)]);let cnt=0;const go=(a)=>{if(a.length===2*r){if(!a.some(x=>x))return;const ka=span(r).map(i=>a[2*i]-a[2*i+1]);if(span(r).every(i=>-a[2*i+1]+l*ka[i]<=0&&/* other prefix */true)){// full membership: prefix through B_i and through D_i in the final basis
     // r = sum a_j c_j ; final gaps P=p+l d, Q=q-l d ; p=(1-l)P... solve: p=P-l d, q=Q+l d, d=P+Q -> p=(1-l)P-lQ, q=lP+(1+l)Q
     const inC=span(r).every(i=>(1-l)*a[2*i]+l*a[2*i+1]>=0&&-l*a[2*i]+(1+l)*a[2*i+1]>=0);if(inC){cnt++;const Q=sum(span(r).map(i=>(l-th[i])*ka[i]-a[2*i+1]));T(Q<0,'719');for(const m of dom)T(sum(span(r).map(i=>ka[i]*(m[i]-m[i+1])))<=0,'720')}}return}for(let z=0;z<=(n<4?n:2);z++)go([...a,z])};go([]);console.log('cone vectors',n,cnt)}
}
{// constant term (8.2) and positivity in the first chart
 for(const n of [2,3]){const w=S.source(n-1),N=w.length,one=S.mono(Array(N).fill(0)),zero=new Map();let M=S.eye(n).map(r=>r.map(v=>v?one:zero));const f=factor(n,5);
  for(const [L,u] of w){const E=S.Smat(n,L),i=Math.abs(L);M=M.map(r=>r.map((_,c)=>S.padd(...r.map((q,k)=>E[k][c]?q:zero))));M=M.map(r=>r.map((q,c)=>c<i?S.pshift(q,S.unit(N,u)):q))}
  const pdet=A=>A.length===1?A[0][0]:S.padd(...A[0].map((q,c)=>q.size?S.pscale(S.pmul(q,pdet(A.slice(1).map(r=>r.filter((_,j)=>j!==c)))),c%2?-1:1):zero));
  const E=all(n).map(k=>S.padd(...S.subsets(n,k).map(s=>pdet(s.map(i=>s.map(j=>M[i-1][j-1]))))));T(E[n-1].size===1,'det mono');const dk=[...E[n-1]][0];console.log(n,'E sizes',E.map(x=>x.size),dk);
  for(const l of S.parts(n)){let F=S.padd(...S.mInE(l,n).map(([c,q])=>S.pscale(q.slice(1).reduce((p,k)=>S.pmul(p,E[k-1]),E[q[0]-1]),c)));F=S.pshift(F,dk[0].split(',').map(x=>-x));const neg=[...F].filter(x=>x[1]<0).length;T(!neg,'positive '+l);
   const CT=[...F].filter(([k])=>f.outer.every(p=>+k.split(',')[p]===0)),val=sum(CT.map(([k,v])=>v*k.split(',').reduce((q,e,j)=>q*f.X[j]**+e,1)))*S.det(f.A);T(near(val,S.imm(S.phi(l),f.A)),'CT '+l+val+' '+S.imm(S.phi(l),f.A));console.log(' ',l.join(),'terms',F.size,'sum coef',sum([...F.values()]),'CT terms',CT.length,n===2?[...F].map(x=>x.join(':')).join(' | '):'',CT.length<8?JSON.stringify(CT):'')}
  console.log('outer',f.outer,'word',w.map(x=>x[0]).join(' '))}
}
{// Section 4: the whole reduction; form, class of the matrix and terminal form after every move
 for(const n of [2,3,4,5]){const R=S.reduce(n);let X=span(R.N).map(i=>0.4+((i*7919)%13)/6),B=S.form(R.log[0].w,R.N);const l=S.parts(n)[0],v0=S.spectral(l,S.evalWord(n,R.log[0].w,X));T(B.flat().every(Number.isInteger),'whole');for(const s of R.log.slice(1)){if(s.k!=null){const X2=S.mutX(X,B,s.k);B=S.mutB(B,s.k);X=X2}T(Math.abs(S.spectral(l,S.evalWord(n,s.w,X))/v0-1)<1e-6,'class '+n);const act=s.w.map(x=>x[1]),F=S.form(s.w,R.N);T(act.every(a=>act.every(b=>F[a][b]===B[a][b])),'form '+n)}const o=all(n-1).flatMap(i=>[R.end.find(x=>x[0]===i)[1],R.end.find(x=>x[0]===-i)[1]]),M=o.map(a=>o.map(b=>B[a][b]));T(JSON.stringify(M)===JSON.stringify(S.bandM(n-1).map(r=>r.map(x=>x||0)))||M.every((r,i)=>r.every((v,j)=>v===S.bandM(n-1)[i][j])),'band');T(S.det(M)===n*n,'det');T(S.pfaff(S.bandM(n-1))===n,'pfaffian')}
 for(const [k,[,L,R,n]] of Object.entries(S.MV))for(const x of [.3,1,2,5]){const a=S.prodW(L(x),n),b=S.prodW(R(x),n);T(a.flat().every((v,i)=>near(v,b.flat()[i])),'move '+k)}}
{// Lemma 7.4 for size two, by counting broken lines; Lemma 5.1; (7.17); (5.5)
 for(const Q of [S.QA.a,[-3.1,.63],[-.21,4.7]])for(const k of [1,2,3]){const th=S.theta2([-k,-k],Q,2*k),F=S.pshift(S.mPath([2*k],S.rot(2,0),2),[-k,0,-k]),G=new Map([...F].map(([e,v])=>{const q=e.split(',').map(Number);return[[-q[0]||0,-(q[0]+q[1])||0].join(),v]}));T(S.psame(th,G),'theta '+k)}
 const a=S.thOf(S.TH[0]),b=S.theta2([-2,-2],S.QA.a,4),d=S.padd(S.pmul(a,a),S.pscale(b,-1));T(d.size===1&&d.get('0,0')===2,'square');
 const q=S.theta2([-1,-1],[-1.737,-1.243],8);T(q.get('-1,-1')===1&&q.size===5&&q.get('3,2')===2&&q.get('7,5')===1&&q.get('4,3')===2&&q.get('1,1')===1,'last chart');
 for(let i=0;i<5;i++)for(let j=0;j<5;j++)for(const s of [-3,-2,-1,1,2]){if(i===j)continue;const A=S.thOf(S.TH[i]),B=S.thOf(S.TH[j]),F=S.padd(A,S.pscale(B,s));T(S.hull([...A.keys(),...B.keys()].map(k=>k.split(',').map(Number))).every(c=>F.get(c.join())),'corner')}
 T(S.labRun(3,[1,1,1,0,0],8).length<9&&S.labRun(3,[2,0,1,0,0],8).length===9,'labels')}
console.log(ok+' passed, '+bad+' failed');process.exit(bad?1:0);
