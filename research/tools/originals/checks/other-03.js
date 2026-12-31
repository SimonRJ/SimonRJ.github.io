// Checks for the Other-03 page: node research/tools/originals/checks/other-03.js
// The functions behind the pictures against a calculation of their own, and the numbers that the notes quote.
const fs=require('fs'),path=require('path'),vm=require('vm'),A=path.join(__dirname,'../../../../assets/papers/');
const el=()=>({textContent:'{"id":"other-03"}',setAttribute(){},appendChild(){},append(){}}),W={paperScenes:{},visualLessons:{},document:{querySelector:el,createElementNS:el,createElement:el},console,queueMicrotask,Math,JSON};W.window=W;vm.createContext(W);
for(const f of ['written.js','other-03-viz.js','other-03-more.js'])vm.runInContext(fs.readFileSync(A+f,'utf8'),W,{filename:f});
const {parts,chi,Ud,Cd,X,al}=W.O3,B=W.O3M,pi=Math.PI,rg=(a,b)=>Array.from({length:b-a+1},(_,i)=>a+i),sum=a=>a.reduce((x,y)=>x+y,0);let ok=0,bad=0;
const T=(c,m)=>{c?ok++:(bad++,console.log('BAD',m))},near=(a,b,e,m)=>T(Math.abs(a-b)<=e,m+': '+a+' and '+b);
// ---- characters: orthogonality, the constant term of Frobenius for two lines, the shares quoted in the notes
const fact=n=>n<2?1:n*fact(n-1),zee=m=>{const c={};m.forEach(k=>c[k]=(c[k]||0)+1);return Object.entries(c).reduce((a,[k,v])=>a*k**v*fact(v),1)};
for(const n of [4,5,6,7]){const P=parts(n);for(const l of P)for(const k of P)near(sum(P.map(m=>chi(l,m)*chi(k,m)/zee(m))),l===k?1:0,1e-9,'orthogonal '+n)}
for(const n of [4,5,6,7])for(const l of parts(n).filter(p=>p.length===2))for(const m of parts(n))T((B.FR(l,m)[0]||0)===chi(l,m),'constant term '+l+' '+m);
const best=(n,f)=>Math.max(...parts(n).map(l=>parts(n).filter(m=>f(chi(l,m))).length));T(best(5,v=>v<0)===3&&best(5,v=>v===0)===4&&parts(5).length===7,'n = 5');
{const v=parts(7).map(m=>chi([4,2,1],m)),s=parts(7).map(m=>chi([1,1,1,1,1,1,1],m));T(v.length===15&&v.filter(x=>x<0).length===7&&v.filter(x=>x===0).length===3&&s.filter(x=>x<0).length===7,'row 4 2 1')}
// ---- partition numbers, the limit law, admissible columns
const PN=B.PN();T(PN[100]===190569292&&PN[5]/PN[7]===7/15,'p(n)');near(PN[996]/PN[1000],.8535,5e-4,'four boxes');near(Math.exp(2*al*10)/(4*Math.sqrt(3)*100)/PN[100],1.0457,1e-4,'Hardy-Ramanujan');
for(const [n,k,x] of [[7,1,.5],[12,2,.8],[16,1,1]]){const s=Math.sqrt(n)/al,P=parts(n),e=1e-12;near(B.TAIL(n,k,x),P.filter(p=>p.filter(v=>v===k).length>=x*s/k-e).length/P.length,1e-12,'tail law')}
for(const k of rg(1,4))near(B.TAIL(2600,k,1),Math.exp(-1),.03,'limit law');
{const s=1e4/al,r=Math.sqrt(.75*s),t1=Math.floor(3.25*r),t2=Math.floor(3*r),L=[t1+4,t1,t2+2,t2,t2,t2,t2,t2];T(L.join()==='252,248,231,229,229,229,229,229'&&sum(L)===1876,'the eight lines');for(const [n,v] of [[1e12,.954],[1e20,.9995]])near(Math.exp(-2*al*24*Math.sqrt(.75*Math.sqrt(n)/al)/Math.sqrt(n)),v,1e-3,'enough ones')}
// ---- the average over a loop, the count of sequences
for(const [r,e] of [[.5,0],[1,.2],[1.5,.25]])near(sum(B.LOOP(r,e).map(p=>p.v))/720,6,1e-6,'loop');T(sum(rg(0,8).map(n=>n?parts(n).length:1))===67,'67 sequences');
// ---- power sums after division by the mean
near(sum(B.CLUSTER.map(z=>z[0])),200,1e-9,'first moment');near(sum(B.CLUSTER.map(z=>z[1])),0,1e-9,'first moment');[[1,1],[5,1.05],[20,1.2]].forEach(([k,v])=>near(Math.hypot(...B.RK(k)),v,.006,'R_'+k));T(rg(1,24).every(k=>Math.hypot(...B.RK(k))>.5),'at least half');
// ---- near a pass: Gaussian constants by summation, the two polynomials against their definitions
{const h=.05,G=rg(-140,140).map(i=>i*h),w=x=>Math.exp(-x*x/2)*h/Math.sqrt(2*pi);let g2=0,g3=0;const c=.2,H=rg(-35,35).map(i=>i*c),u=x=>Math.exp(-x*x/2)*c;for(const x of G)for(const y of G)g2+=w(x)*w(y)*(x-y)**2;for(const x of H)for(const y of H)for(const z of H)g3+=u(x)*u(y)*u(z)*((x-y)*(y-z)*(x-z))**2;near(B.GB(1),1/Math.sqrt(2*pi),1e-12,'g1');near(B.GB(2),g2/(2*pi),1e-6,'g2');near(B.GB(3),g3/(2*pi)**3,1e-4,'g3')}
for(const th of [.3,1,2,2.9])for(const L of rg(3,14)){const x=Math.cos(th),y=Math.sin(th),b=B.BEND(L,th),e=1e-4,f=v=>Ud(L-1,v);near(f(x),Math.sin(L*th)/y,1e-7*L,'U');near(8*Cd(L-3,x),b.U2,1e-6*Math.max(1,Math.abs(b.U2)),'(8.1)');near((f(x+e)-2*f(x)+f(x-e))/e/e,b.U2,1e-3*Math.max(10,Math.abs(b.U2)),'second derivative');
 for(const m of [1,3]){const S=B.STEPS(m,L-1);near(sum(S.map(([w,k])=>w*Math.cos(k*th))),m===1?Ud(L-1,x):Cd(L-1,x),1e-7*L**6,'arrows');near(sum(S.map(([w,k])=>w*Math.sin(k*th))),0,1e-8*L**4,'real')}
 const S=Math.sin(L*th);if(L*L*y*y>6&&Math.abs(S)>6/(L*y*y))T(f(x)*b.U2<0,'Lemma 8.1')}
for(const m of [1,3])for(const b of rg(0,2*m))T((b*b+(2*m-b)**2)/2===m*m+(b-m)**2,'even split');
// ---- the edge: blocks, exponents, tail events
for(const [N,v] of [[2,.798],[16,.451],[1024,.065]])near(B.bmax(N),v,6e-4,'block '+N);near(1-.1*Math.log(4*Math.E),.761,1e-3,'first exponent');near(7/16+.1*Math.log(3.5),.5628,1e-4,'second exponent');T(1-.1*Math.log(4*Math.E)>.55&&7/16+.1*Math.log(3.5)>.55,'both above 11/20');
for(const i of rg(2,20))T(sum(B.HB(i))<8*2**(-7*i/16),'Hoelder sum');for(const u of [-.5,-.2,.1,.5])T(-u-Math.log(1-u)<=u*u,'moments');for(const d of rg(0,180))T(Math.max(Math.abs(Math.cos(d*pi/180)),Math.abs(Math.cos(d*pi/90)))>=.5-1e-12,'two cosines');
for(const J of rg(1,40))T(sum(rg(1,J).map(l=>(2*J)**(J-1)/fact(l-1)/fact(J-l)))<=(4*Math.E)**J,'Lagrange');
{const x=[0,...rg(1,4096).map(()=>1)];near(B.YD(x,1,5),0,1e-12,'no change for mean values');const yk=(d,k)=>((1-d)**k-1)/(k*Math.sqrt(d));for(const i of rg(2,9)){const d=2**-i,S=sum(rg(1,60000).map(k=>yk(d,k)**2));T(S>.0998&&S<2,'second moment');T(rg(1,999).every(k=>Math.abs(yk(d,k))<=Math.min(Math.sqrt(d),1/(k*Math.sqrt(d)))+1e-12),'size of y_k')}}
// ---- the passes of the sample, and the inverse function
for(const [q,r,t,h] of [[1,.7934,133.15],[2,.8862,131.72,.8799],[2.5,.9084,131.43],[3,.9239,131.24,.9772],[5,.9576,130.81],[8,.9802,130.46]]){const p=B.best(q),x=p.rho*Math.cos(p.th),y=p.rho*Math.sin(p.th),H=B.HC(x,y);near(H[2],q,1e-7,'pass');near(H[3],0,1e-7,'pass');near(p.rho,r,6e-5,'|z_'+q+'|');near(p.th*180/pi,t,6e-3,'angle '+q);if(h)near(p.top,h,6e-5,'height '+q);near(p.top,p.grid.top,.02,'height on the grid')}
for(const q of [2,3,5,8]){const p=B.best(q),R=Math.exp(-p.top/q),L=B.RAYS(q,.98,48);L.forEach((r,i)=>r.forEach(([x,y],j)=>{const s=.04+.02*j,[a,b]=B.HC(x,y),m=Math.hypot(x,y)*Math.exp(-a/q);if(j%8===0||j===47){near(m,s*R,1e-7,'G(psi(w)) = w');T(Math.hypot(x,y)<=s+1e-9,'(7.1)')}}))}near(Math.exp(-B.best(3).top/3),.722,5e-4,'R');
{const [d,M]=B.top1(),E=B.EDGE(X);T(M>E[0][1]&&M>E[180][1],'Lemma 6.2');near(M,1.241,1e-3,'M*');T(Math.abs(d)===130,'where')}
// ---- zeros
for(const n of rg(1,48)){const p=B.CORES()[n];T(p&&sum(p)===n&&p.every((v,i)=>!i||v<=p[i-1]),'core '+n);if(p)p.forEach((v,i)=>rg(0,v-1).forEach(j=>T(B.hook(p,i,j)%4!==0,'hook')));if(p&&n>4&&n<=12)parts(n).filter(m=>m.includes(4)).forEach(m=>T(chi(p,m)===0,'zero'))}
for(const n of rg(1,14)){const s=Math.floor(Math.sqrt(n)),b=n-s*s,l=[s+b,...Array(s-1).fill(s)],a=Math.ceil(4*Math.sqrt(n));T(s+b+s-1<4*Math.sqrt(n),'longest hook');parts(n).filter(m=>m[0]>2*s+b-1).forEach(m=>T(chi(l,m)===0,'long part'));T(a>=2*s+b-1,'a')}
near(Math.exp(-4*al),.0059,5e-5,'one size');near((1-B.QQ)**777,.0099,1e-4,'777 sizes');near(sum(B.IE(12)),(1-B.QQ)**12,1e-12,'inclusion and exclusion');near(2/pi*Math.asin(.2),.128,3e-4,'red zones');
console.log(ok+' checks passed, '+bad+' failed');process.exit(bad?1:0);
