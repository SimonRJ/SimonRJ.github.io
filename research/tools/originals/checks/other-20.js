// Checks for the Other-20 page: node research/tools/originals/checks/other-20.js
// The functions behind the pictures against a calculation of their own, and the numbers that the notes quote.
const fs=require('fs'),path=require('path'),vm=require('vm'),A=path.join(__dirname,'../../../../assets/papers/');
const el=()=>({textContent:'{"id":"other-20"}',setAttribute(){},appendChild(){},append(){}}),W={paperScenes:{},visualLessons:{},document:{querySelector:el,createElementNS:el,createElement:el},console,queueMicrotask,Math,JSON};W.window=W;vm.createContext(W);
for(const f of ['written.js','other-20-viz.js'])vm.runInContext(fs.readFileSync(A+f,'utf8'),W,{filename:f});
const O=W.O20,{parts,chi,conj,even,law,PC,dodd,hook,CORE4,Geg,tent,psi,xi,wt}=O,pi=Math.PI,al=pi/Math.sqrt(6),rg=(a,b)=>Array.from({length:b-a+1},(_,i)=>a+i),sum=a=>a.reduce((x,y)=>x+y,0);let ok=0,bad=0;
const T=(c,m)=>{c?ok++:(bad++,console.log('BAD',m))},near=(a,b,e,m)=>T(Math.abs(a-b)<=e,m+': '+a+' and '+b);
const fact=n=>n<2?1:n*fact(n-1),mult=m=>{const c={};m.forEach(k=>c[k]=(c[k]||0)+1);return c},zee=m=>Object.entries(mult(m)).reduce((a,[k,v])=>a*k**v*fact(v),1);
// ---- characters, mirror images, sign laws, the exact table
for(const n of [4,5,6,7]){const P=parts(n);for(const l of P)for(const k of P)near(sum(P.map(m=>chi(l,m)*chi(k,m)/zee(m))),l===k?1:0,1e-9,'orthogonal '+n);for(const l of P)for(const m of P)T(chi(conj(l),m)===(even(m)?1:-1)*chi(l,m),'mirror')}
for(const n of rg(3,9)){const P=parts(n);for(const m of P){const L=law(P.map(l=>chi(l,m)));near(sum(L),1,1e-12,'sum 1');if(!even(m))near(L[0],L[2],1e-12,'odd column')}}
T(parts(5).map(l=>chi(l,[2,1,1,1])).sort((a,b)=>a-b).join()==='-2,-1,-1,0,1,1,2','column of a swap');
for(const [n,,z,g,e] of O.T2.slice(0,3)){const P=parts(n),R=P.map(l=>P.map(m=>chi(l,m))),all=R.flat(),q=law(all),ev=law(R.flatMap(r=>r.filter((_,j)=>even(P[j]))));near(q[1],z,6e-5,'zeros '+n);near(q[2]/(q[0]+q[2]),g,6e-5,'signs '+n);near(ev[2]/(ev[0]+ev[2]),e,6e-5,'even '+n)}
T(O.T2.every(r=>r[1]===PC(1,30)[r[0]]),'p(n)');near(2/Math.log(28),.6002,1e-4,'2/log 28');near(2/Math.log(1e6),.145,3e-4,'2/log 10^6');
{const P=parts(8);T(P.length===22&&P.filter(l=>chi(l,[8])).length===8,'hooks');for(const n of rg(3,10))T(parts(n).filter(l=>chi(l,[n])).length===n,'hooks '+n)}
near(Math.sqrt(6)/(2*pi)*100*Math.log(1e4),359,.1,'typical rows');
// ---- colours and counting
const direct=(c,n)=>{let o={0:1};for(let i=0;i<c;i++){const q={};for(const a in o)rg(0,n-a).forEach(k=>q[+a+k]=(q[+a+k]||0)+o[a]*parts(k).length);o=q}return o[n]};
for(const c of [1,2,3])for(const n of rg(1,9))T(PC(c,n)[n]===direct(c,n),'p_c '+c+' '+n);T(PC(2,2)[2]===5&&PC(1,30)[30]===5604&&PC(2,30)[30]===589128,'counts');T(PC(1,7)[5]===7&&PC(1,7)[7]===15,'7/15');near(PC(1,1000)[996]/PC(1,1000)[1000],.8535,5e-4,'four boxes');
for(const n of rg(2,24)){const P=parts(n),D=P.filter(m=>m.every((k,i)=>k%2&&k!==m[i-1]));T(D.length===dodd[n],'distinct odd '+n);T(P.filter(even).length===(P.length+D.length)/2,'even types '+n)}T((5604+dodd[30])/2===2811&&dodd[30]===18,'n = 30');
for(const c of rg(1,6))for(const x of [.3,1,2.2])near(O.gcdf(c,x),sum(rg(0,19999).map(i=>O.gdens(c,(i+.5)*x/2e4)))*x/2e4,1e-6,'Gamma law');near(1e2/al,77.97,.01,'s_n');
{const f=a=>sum(rg(0,a).map(i=>i%2?-1:1))/(a+1);near(f(4)*f(2),1/15,1e-12,'type D');near(f(4),.2,1e-12,'type D')}
// ---- 4-cores
T(CORE4(14).join()==='5,2,2,2,1,1,1','core 14');for(const n of rg(4,48)){const p=CORE4(n);T(p&&sum(p)===n&&p.every((v,i)=>rg(0,v-1).every(j=>hook(p,i,j)%4)),'core '+n);if(n<=11)parts(n).filter(m=>m.includes(4)).forEach(m=>T(chi(p,m)===0,'zero'))}
// ---- the sign polynomials and the two sines
for(const m of [1,2,3])for(const g of rg(0,9))for(const x of [-.7,.2,.9]){/* coefficient of t^g in (1-2xt+t^2)^(-m) */let s=[1,...Array(9).fill(0)];for(let k=0;k<m;k++){const u=Array(10).fill(0);rg(0,9).forEach(i=>u[i]=s[i]+(i>0?2*x*u[i-1]:0)-(i>1?u[i-2]:0));s=u}near(Geg(m,g,x),s[g],1e-6,'Gegenbauer')}
for(const N of [2,5,12,40])for(const a of [.3,1.2,2.8])near(Geg(1,N-1,Math.cos(a)),Math.sin(N*a)/Math.sin(a),1e-8,'sine quotient');
for(const N of [30,60,120])for(const a of rg(5,175)){const t=a*pi/180,s=Math.sin(N*t);if(N*Math.sin(t)>Math.sqrt(6)&&Math.abs(s)>6/(N*Math.sin(t)**2))T(Geg(3,N-3,Math.cos(t))*s<0,'opposite signs')}
for(const x of [0,.7,pi/3,2,pi,4,7])near(tent(x),sum(rg(0,99999).map(i=>{const u=2*pi*(i+.5)/1e5;return Math.sin(u)*Math.sin(u+x)<0?1:0}))/1e5,3e-5,'(5.1)');near(tent(pi/3),1/3,1e-12,'60 degrees');
T(O.SAD.length===162&&O.Psi(0)===0&&O.Psi(500)>.4&&O.Psi(500)<.5,'dial');for(const [m,s] of [[9,.2],[1001,1/501]])near(sum(rg(0,Math.floor(m/2)).map(i=>i%2?-1:1))/(Math.floor(m/2)+1),s,1e-12,'parity');
// ---- the saddle points of random functions, and the speed of the angle
{let good=0;for(let t=0;t<40;t++){O.fresh();const p=O.pass(5);if(!p.good)continue;good++;const [x,y]=p.z,v=O.F(x,y);near(v[0],5,1e-8,'saddle');near(v[1],0,1e-8,'saddle');const h=1e-5,a=O.newton(5+h,x,y),b=O.newton(5-h,x,y),d=(Math.atan2(a[1],a[0])-Math.atan2(b[1],b[0]))/(2*h);near(d,-v[3]/(v[2]**2+v[3]**2),1e-6,'(4.1)')}T(good>20,'good paths '+good)}
// ---- normalised characters: contents, the product rule, weights
const Sig=(l,r)=>{const n=sum(l),k=sum(r);if(k>n)return 0;let f=1;rg(0,k-1).forEach(i=>f*=n-i);return f*chi(l,[...r,...Array(n-k).fill(1)].sort((a,b)=>b-a))/chi(l,Array(n).fill(1))};
for(const n of rg(2,9))for(const l of parts(n)){near(Sig(l,[2]),2*sum(l.flatMap((v,r)=>rg(0,v-1).map(x=>x-r))),1e-7,'contents');near(Sig(l,[2])**2,Sig(l,[2,2])+4*Sig(l,[3])+2*Sig(l,[1,1]),1e-6,'product rule')}
T(wt([4,2])===3.5&&wt([2,2])===2.5&&wt([3])===2&&wt([1,1])===2,'weights');
// ---- the digamma function, the inverse function and the free cumulants
near(psi([1,0])[0],-.5772156649,1e-9,'psi(1)');near(psi([10,0])[0],2.2517525891,1e-9,'psi(10)');near(psi([0,1])[1],.5+pi/2/Math.tanh(pi),1e-9,'x = 0');near(psi([.5,1])[1],pi/2*Math.tanh(pi),1e-9,'x = 1/2');
for(const y of [.05,.3,1,2]){const x=xi(y);T(x>0&&x<.5,'red curve');near(psi([x,y])[1],pi/2,1e-9,'red curve')}
{const inv=y=>{let a=0,b=y+1;for(let i=0;i<200;i++){const m=(a+b)/2;Math.exp(psi([.5+m,0])[0])<y?a=m:b=m}return a},c=[1/24,3/640,1525/580608,615881/199065600];for(const y of [6,8]){const d=inv(y)-y;near(d,-c[0]/y+c[1]/y**3-c[2]/y**5+c[3]/y**7,1e-9,'inverse')}
 [2,4,6,8].forEach((k,i)=>near(O.RC[k],24**(k/2)*c[i],1e-9*O.RC[k],'R_'+k))}
near(2/al*Math.log(2),1.081,1e-3,'middle of the shape');near(Math.log(2)/al,.5405,1e-4,'diagonal');
near(.5-Math.asin(.705)/pi,O.NU[2][1],5e-4,'nu(4,2)');T(Object.values(O.NU).flat().filter(v=>v!==undefined).every(v=>v<.5),'below one half');near(.9**1000,2e-46,4e-47,'0.9^1000');near(-.5+Math.log(2),.193,1e-3,'moments');near(Math.sqrt(.09/520),.013,3e-4,'error');near(pi*pi/6*25600**4,7e17,1e16,'n');near(Math.sin(100)/100,-.005,1e-4,'fast wave');near(Math.exp(-.7),.497,5e-4,'part k');
// ---- one long cycle: beads and hooks against the character rule, the potential, the ends, k-cores, the middle hook
{const {khooks,strip8,h8,V8,ends8,sign8,G8,coreShare,hookMid,mid8,BP}=O,dim=l=>chi(l,Array(sum(l)).fill(1));
for(const n of [6,8,9])for(const l of parts(n))for(const k of rg(1,n)){const H=khooks(l,k);T(H.length===sum(l.map((v,i)=>rg(0,v-1).filter(j=>hook(l,i,j)===k).length)),'number of hooks');T(sum(H.map(q=>(q.leg%2?-1:1)*dim(strip8(l,q.x,k))))===chi(l,[k,...Array(n-k).fill(1)]),'(8.3) '+l+' '+k)}
{const n=9,k=4,f=[1];for(let i=1;i<30;i++)f.push(f[i-1]*i);for(const l of parts(n)){const D=30,B=rg(1,D).map(i=>(l[i-1]||0)-i+.5),bp=B.filter(y=>y>0),hm=rg(1,D).map(i=>-i+.5).filter(y=>!B.includes(y)),U=z=>Math.sign(z)*Math.log(f[Math.abs(z)-.5])-sum(bp.filter(y=>y!==z).map(y=>Math.log(Math.abs(z-y))))+sum(hm.filter(y=>y!==z).map(y=>Math.log(Math.abs(z-y))));near(sum(B.filter(y=>y>0))-sum(hm),n,1e-9,'(8.2)');khooks(l,k).forEach(q=>near(Math.log(9*8*7*6*dim(strip8(l,q.x,k))/dim(l)),U(q.x)-U(q.x-k)-Math.log(k),1e-9,'Lemma 8.1'))}}
for(const u of [0,.5,2,5]){let a=0;const N=40000;for(let i=0;i<N;i++){const v=Math.log((i+.5)/N/(1-(i+.5)/N));a+=Math.log(Math.abs(u-v))}near(a/N,h8(u),2e-3,'(8.5)')}near((V8(3.001)-V8(2.999))/.002,h8(3),1e-3,'V');T(V8(0)===0&&V8(-2)===-V8(2),'V odd');for(const k of [.2,1,3,6])for(let v=k/2;v<k/2+6;v+=.2)T(V8(v+.2)-V8(v+.2-k)>V8(v)-V8(v-k),'heavier outside');near(h8(0),-.1256,2e-4,'h(0)');
for(const k of [.25,1,2]){let m=0;const N=60000;for(let i=0;i<N;i++)m+=sign8(ends8(),k)[1]%2;near(m/N,(1-Math.exp(-k))/2,8e-3,'sign law odd')}
for(const n of [10,14])for(const k of rg(2,n)){const P=parts(n);near(coreShare(n,k),P.filter(l=>!khooks(l,k).length).length/P.length,1e-12,'cores')}for(const k of [2,3,5,9])T(coreShare(200,k)>=0,'core count');G8.forEach(q=>near(Math.exp(-Math.exp(-q[0])),[.066,.368,.692][q[0]+1],6e-4,'Gumbel'));
for(const n of [5,7,9,11]){const e=[(n+1)/2,...Array((n-1)/2).fill(1)];parts(n).forEach(m=>T(Math.abs(hookMid(m,n))===Math.abs(chi(e,m))&&hookMid(m,n)===chi(e,m),'middle hook'))}for(const n of [5,11,21])T(mid8(n).odd===0,'zero on odd classes');
for(const n of [5,7,8,9]){const P=parts(n),Z=O.hookZeros(n);for(let i=0;i<n;i++)near(Z[i],P.filter(m=>chi([n-i,...Array(i).fill(1)],m)===0).length/P.length,1e-12,'zeros of hooks');T(Z[0]===0,'line');for(let i=0;i<n;i++)near(Z[i],Z[n-1-i],1e-12,'mirror')}T(Math.abs(O.hookZeros(27)[13]-mid8(27).L[1])<1e-12,'middle hook');
// Lemma 9.6 (b), (c), (d) for all small sizes
for(let n=2;n<=16;n++){const P=parts(n),p=P.length,q=parts(n+1).length,o=P.filter(m=>!even(m)).length,M=O.hookZeros(n).map(z=>Math.round(p*(1-z))),K=O.hookZeros(n+1).map(z=>Math.round(q*(1-z)));for(let i=1;i<n;i++)T(M[i-1]<=K[i]+M[i],'9.6 b');if(n%2)T(M[(n-1)/2]<=p-o,'9.6 c');else T(M[n/2-1]<=K[n/2]+o,'9.6 d');T(2*o<=p,'9.6 e')}
// Section 9.5: the hook values, the two relations behind the proof, and the six numbers
{const {hookVal,twin,NUS,six}=O;for(const n of [4,5,6,7,8])for(const m of parts(n))for(let i=0;i<n;i++)T(hookVal(m,n,i)===chi([n-i,...Array(i).fill(1)],m),'hook value');
const F=(P,k,m)=>{const N=4096;let r=0;for(let a=0;a<N;a++){const v=2*pi*(a+.5)/N,u=4*Math.sin(v/2)**2,g=4*Math.sin(v)**2;r+=P(v)*u**k*(g/4)**m}return r/N};
for(const nu of NUS){const n0=sum(nu),i0=(n0-1)/2,P=v=>{let x=1,y=0;const mul=(a,b)=>{[x,y]=[x*a-y*b,x*b+y*a]};nu.forEach(p=>mul(1-Math.cos(p*v),-Math.sin(p*v)));const c=1-Math.cos(v),s=-Math.sin(v),d=c*c+s*s;mul(c/d,-s/d);mul(Math.cos(i0*v),-Math.sin(i0*v));return x};
for(let k=0;k<=5;k++)for(let m=0;m<4;m++){const n=n0+2*k+4*m,j=(n-1)/2,w=hookVal([...nu,...Array(2*k).fill(1),...Array(2*m).fill(2)],n,j);near((i0+m)%2?-(4**m)*F(P,k,m):4**m*F(P,k,m),w,1e-6*Math.max(1,Math.abs(w)),'(9.11)');if(k<4)near(4*F(P,k,m+1),4*F(P,k+1,m)-F(P,k+2,m),1e-7*(1+Math.abs(F(P,k+1,m))),'(9.12)')}
for(let m=0;m<4;m++){const [n,a,b]=twin(nu,m);T(Math.sign(a*b)===-Math.sign(Math.round(1e6*F(P,2,m)*F(P,0,m+1))),'(9.13)')}}
for(let G=.1;G<=4.001;G+=.1)for(let p=-2;p<=7;p+=.25){const S=six(G,p);T(S.ok.filter(Boolean).length<=3,'never four');for(let k=0;k<4;k++)near(S.X[k+2],4*S.X[k+1]-G*S.X[k],1e-6*(1+Math.abs(S.X[k+2])),'(9.14)')}}
// Lemma 9.8: both cases of (9.5), the sum (9.6), the mean bound (9.7), the angle bound; Lemma 9.9: scales and zeros
{const {cosums,dens,frs,slope,quo,ZR,near0,onCircle}=O;let a=0;for(let i=1;i<=200;i++)for(const q of [1,2,3,5,8,13,30,60]){const b=i/400,w=q*near0(b),h=Math.max(...cosums(b,q,4000).map(v=>v[1]));w>=.05?a=Math.max(a,h*w):T(h<=0,'(9.5) second case '+b+' '+q)}T(a<1,'(9.5) first case '+a);
T(dens(pi,400).join()==='1,7,106,113'&&dens(Math.SQRT2,400).slice(0,6).join()==='1,2,5,12,29,70','best denominators');let mx=0;for(const b of [pi,Math.SQRT2,.5,1/3,.3001,1e-3,.0101,Math.E,(1+Math.sqrt(5))/2,.12345678])mx=Math.max(mx,sum(rg(1,60000).map(q=>frs(b,q))));T(mx<8,'(9.6) '+mx);console.log('(9.6) largest sum',mx.toFixed(2));
near(sum(rg(0,99999).map(i=>2/(2*i+1)**2)),2.467,1e-3,'beta one half');near(Math.abs(10*pi-31),.416,1e-3,'10 pi');T(Math.abs(pi-22/7)<1/742,'22/7');
let top=-9;for(const s of [20,60,200,600]){const E=rg(1,Math.floor(s)).map(m=>1/(Math.exp(m/s)-1)),rho=Math.exp(-1/s);for(let i=0;i<=4000;i++){const v=pi*i/4000;let r=0;E.forEach((e,j)=>{const m=j+1,k=Math.min(rho**m,1-4**(-Math.floor(Math.log2(m))-1));r+=e*.5*Math.log(1-2*k*Math.cos(m*v)+k*k)});top=Math.max(top,r/s)}}T(top<3,'(9.7) '+top);console.log('(9.7) largest value / s',top.toFixed(3));
for(let u=.1;u<=1;u+=.1)for(let r=.05;r<=u;r+=.05)for(let x=0;x<pi;x+=.2){const f=k=>Math.sqrt(1-2*k*Math.cos(x)+k*k);T(f(u)<=Math.sqrt(u/r)*f(r)+1e-12,'radius')}
near(1/(Math.exp(10/77.97)-1),7.31,.01,'e_10');near(Math.log(Math.E/(Math.E-1)),.459,1e-3,'large parts');T(Math.abs(slope(1e10)-.4)<.05,'slope');for(const m of [1100,1500,1900])near(Math.log(quo(m,1,.7)),-.7+.5*Math.log(((m+1-ZR[0][0])**2+81)/((m-ZR[0][0])**2+81)),1e-12,'quotient')}
{const M=mid8(27);console.log('middle hook n = 27',M.L.map(v=>v.toFixed(4)).join(' '),'even',M.E.map(v=>v.toFixed(4)).join(' '))}{const M=mid8(21);console.log('n = 21',M.L.map(v=>v.toFixed(4)).join(' '),'cores 200/33',coreShare(200,33).toFixed(4),'120/24',coreShare(120,24).toFixed(4))}}
// ---- the covariance (7.5) and its logistic form (7.5'), for Q_2 = z^2-2 and Q_4 = z^4-4z^2+c
{const N=60000,U=40,h=2*U/N,F=u=>1/(1+Math.exp(-al*u)),d2=u=>2*u,d4=u=>4*u**3-8*u;let f2=0,f4=0,c22=0,c24=0,c44=0;const M=Array(9).fill(0);
 for(let i=0;i<N;i++){const u=-U+(i+.5)*h,w=Math.exp(-al*u);f2+=d2(u)*F(u)*h/2;f4+=d4(u)*F(u)*h/2;c22+=f2*f2*w*h;c24+=f2*f4*w*h;c44+=f4*f4*w*h;f2+=d2(u)*F(u)*h/2;f4+=d4(u)*F(u)*h/2;const p=al*F(u)*(1-F(u))*h;for(let k=0;k<9;k++)M[k]+=p*u**k}
 const l22=(M[4]-M[2]**2)/al,l24=(M[6]-M[2]*M[4]-4*(M[4]-M[2]**2))/al,l44=(M[8]-M[4]**2-8*(M[6]-M[2]*M[4])+16*(M[4]-M[2]**2))/al;
 near(c22/l22,1,1e-4,'logistic form 22');near(c24/l24,1,1e-4,'logistic form 24');near(c44/l44,1,1e-3,'logistic form 44');near(l22,64/5*Math.sqrt(6)/pi,1e-6,'variance of G2');near(l24/Math.sqrt(l22*l44),Math.sqrt(80/161),1e-6,'correlation 80/161');near(.5-Math.asin(Math.sqrt(80/161))/pi,.2510,5e-5,'nu(4,2)');near(M[2]*al*al,pi*pi/3,1e-6,'logistic variance')}
console.log(ok+' checks passed, '+bad+' failed');process.exit(bad?1:0);
