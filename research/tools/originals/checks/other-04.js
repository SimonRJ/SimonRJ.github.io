// Checks for the Other-04 page: node research/tools/originals/checks/other-04.js [slug]
// 1. Every formula in the notes that contains only numbers is worked out and compared. 2. The functions behind the pictures
// against a calculation of their own. 3. The numbers that the notes quote.
const fs=require('fs'),path=require('path'),vm=require('vm'),HERE=__dirname,A=path.join(HERE,'../../../../assets/papers/');let ok=0,bad=0;
const T=(c,m)=>{c?ok++:(bad++,console.log('BAD',m))},near=(a,b,e,m)=>T(Math.abs(a-b)<=e,m+': '+a+' and '+b),pi=Math.PI,rg=(a,b)=>Array.from({length:Math.max(0,b-a+1)},(_,i)=>a+i),sum=a=>a.reduce((x,y)=>x+y,0);
// ---- the arithmetic in the notes
const group=(s,i)=>{if(s[i]!=='{')return s[i]==='\\'?(m=>[m[0],i+m[0].length])(/^\\[a-z]+/.exec(s.slice(i))||['']):[s[i],i+1];let d=0,j=i;do{d+=s[j]==='{'?1:s[j]==='}'?-1:0;j++}while(d&&j<s.length);return [s.slice(i+1,j-1),j]};
const js=s=>{s=s.replace(/\\[dt]frac/g,'\\frac');for(const k of ['\\frac','\\sqrt'])for(let i;(i=s.lastIndexOf(k))>=0;){let j=i+5;while(s[j]===' ')j++;const [a,p]=group(s,j);if(k==='\\sqrt'){s=s.slice(0,i)+'(Math.sqrt('+a+'))'+s.slice(p);continue}let q=p;while(s[q]===' ')q++;const [b,r]=group(s,q);s=s.slice(0,i)+'(('+a+')/('+b+'))'+s.slice(r)}
 for(let i;(i=s.indexOf('^'))>=0;){const [a,p]=group(s,i+1);s=s.slice(0,i)+'**('+a+')'+s.slice(p)}
 return s.replace(/\\(log|cos|sin|cosh)\s*\(/g,'Math.$1(').replace(/\\(log|cos|sin|cosh)\s*([\d.]+(?:\*\*\([^()]*\))?)/g,'Math.$1($2)').replace(/\\pi/g,'Math.PI').replace(/(?<![A-Za-z.])e(?=\*\*)/g,'Math.E').replace(/(\d|\))\s*(?=Math\.|\()/g,'$1*').replace(/\)\s*(?=\d)/g,')*').replace(/log\*\(|sqrt\*\(|cos\*\(/g,m=>m.replace('*',''))};
const value=s=>{const pc=/\\%\s*$/.test(s);let t=js(s.replace(/\\%/g,'').replace(/\{,\}|\\[,;!:]|\\(left|right|bigl?|bigr|displaystyle)\b/g,'').replace(/\\cdot|\\times/g,'*').replace(/\\qquad|\\quad/g,' ')).trim();if(!t||/\\/.test(t)||/[A-Za-z]/.test(t.replace(/Math\.(log|cosh?|sin|sqrt|PI|E)/g,'')))return NaN;t=t.replace(/[{]/g,'(').replace(/[}]/g,')');try{const v=Function('return '+t)();return typeof v==='number'?pc?v/100:v:NaN}catch{return NaN}};
const digits=s=>{const m=/^\s*-?\s*(\d[\d{},]*)(?:\.(\d+))?\s*(?:\\cdot\s*10\^\{?(-?\d+)\}?)?\s*(\\%)?\s*$/.exec(s);if(!m)return 0;const e=m[3]?10**+m[3]:1,z=m[1].replace(/\D/g,'');return (m[2]?10**-m[2].length:10**(/0*$/.exec(z)[0].length*(z.length>3?1:0)))*e*(m[4]?.01:1)};
let sums=0;const slugs=process.argv[2]?[process.argv[2]]:['other-04'];
for(const slug of slugs)for(const l of fs.readFileSync(path.join(HERE,'../../notes/'+slug+'.txt'),'utf8').split('\n'))if(!/^[@=~]/.test(l))for(const [,f] of l.matchAll(/\$([^$]+)\$/g))for(const piece of f.split(/\\q?quad|\\Rightarrow|\\iff|,(?![}\d])|:(?!\\)|;/)){
 const P=piece.split(/(\\approx|\\le(?![a-z])|\\ge(?![a-z])|=|<|>|\\ne(?![a-z]))/);for(let i=1;i<P.length;i+=2){const a=value(P[i-1]),b=value(P[i+1]);if(!isFinite(a)||!isFinite(b)||/e\^\{-100\}\)\^/.test(piece))continue;sums++;const e=1e-9*Math.max(1,Math.abs(a)),u=Math.max(digits(P[i-1]),digits(P[i+1]));
  const w=slug+': '+piece.trim()+' ['+a+' '+P[i]+' '+b+']';if(P[i]==='=')T(Math.abs(a-b)<=e||(/\./.test(P[i-1]+P[i+1])&&Math.abs(a-b)<=.51*u),w);else if(P[i]==='\\approx')T(Math.abs(a-b)<=.7*u||Math.abs(a-b)<=.006*Math.abs(a),w);else if(P[i]==='\\ne')T(a!==b,w);else T(/le|</.test(P[i])?a<=b+e:a>=b-e,w)}}
if(process.argv[2]){console.log(sums,'formulas with numbers;',ok,'passed,',bad,'failed');process.exit(bad?1:0)}
T(sums>130,'enough formulas were read: '+sums);
// ---- the page's own functions
const el=()=>({textContent:'{"id":"other-04"}',setAttribute(){},appendChild(){},append(){}}),W={paperScenes:{},visualLessons:{},document:{querySelector:el,createElementNS:el,createElement:el},console,queueMicrotask,Math,JSON};W.window=W;vm.createContext(W);
for(const f of ['written.js','other-04-viz.js','other-04-more.js'])vm.runInContext(fs.readFileSync(A+f,'utf8'),W,{filename:f});
const {parts,chi,P,pc}=W.O4,B=W.O4M,al=pi/Math.sqrt(6);
// ---- characters: orthogonality, the constant term of Lemma 2.3 by brute force, the sign row
const fact=n=>n<2?1:n*fact(n-1),zee=m=>{const c={};m.forEach(k=>c[k]=(c[k]||0)+1);return Object.entries(c).reduce((a,[k,v])=>a*k**v*fact(v),1)};
for(const n of [4,5,6,7]){const Q=parts(n);for(const l of Q)for(const k of Q)near(sum(Q.map(m=>chi(l,m)*chi(k,m)/zee(m))),l===k?1:0,1e-9,'orthogonal '+n)}
{const mul=(p,q)=>{const o={};for(const a in p)for(const b in q){const e=a.split(',').map((v,i)=>+v+ +b.split(',')[i]).join();o[e]=(o[e]||0)+p[a]*q[b]}return o},ct=p=>p['0,0']||0,S=k=>({[k+',0']:1,['0,'+k]:1}),pair={'0,0':2,'1,-1':-1,'-1,1':-1};
 for(const n of [3,4,5,6,7])if(n%2)for(const m of parts(n)){const h=(n-1)/2,f1=m.filter(v=>v===1).length;if(!f1)continue;let F=mul({[-h+','+-h]:1},pair);const col=[...m];col.splice(col.indexOf(1),1);col.forEach(k=>F=mul(F,S(k)));const a=ct(F),b=ct(mul(mul(F,S(1)),S(-1)));T(f1*a-b===2*chi([h,h,1],m),'Lemma 2.3 for '+m)}}
for(const n of rg(2,13)){const Q=parts(n),neg=l=>Q.filter(m=>chi(l,m)<0).length,q=Q.filter(m=>m.every((v,i)=>v%2&&v!==m[i+1])).length,s=neg(Array(n).fill(1));T(s===(Q.length-q)/2,'the sign row '+n);if(n<11)T(Q.every(l=>neg(l)<=s),'no better row '+n)}
// ---- the recipe: independent calculation, and the stored blocks of the older picture
{const r=B.REC(36,.9),M=1e18,Tt=18*Math.LN10,v=Tt**(-1/3);near(r.T,41.4465,1e-4,'T');near(r.v,.28896,1e-5,'v');T(r.N.slice(0,8).join()==='8,3,4,5,6,8,10,13'&&r.L===72&&r.r===857365463,'sizes');near(r.goal/1e8,8.377,1e-3,'goal');near(r.r**2/r.s,.9428,1e-4,'ratio');T(r.R[72]===665160801,'R72');near(r.H[1]/1e28,6.85,.01,'H1');near(r.H[72]/1e14,4.4,.05,'H72');near(r.H[0]/1e35,1.25,.01,'H0');near(r.d[1]/1e-12,1.21,.01,'d1');near(r.d[72]/1e-7,8.28,.01,'d72');
 let R=8;for(let l=1;l<=r.L;l++){let k=Math.ceil(v*R);if(l===1){k=Math.round(v*R);if(k%2===0)k=Math.abs(k-1-v*R)<=Math.abs(k+1-v*R)?k-1:k+1;k=Math.max(1,k)}T(r.N[l]===k,'block '+l);R+=k}}
for(const n of rg(68,90)){const f=[...rg(0,3)].filter(j=>(n-1-3*(5+j)-6)%4===0);T(f.length===1,'one j for '+n);const x=B.FIT(n,5,3);T(x.j===f[0]&&4*x.H0+3*x.H1+2*x.H2+1===n&&x.H0>x.H1&&x.H1>x.H2,'fit '+n)}
for(const [t,L,q,d] of [[6,6925,.693,-20.9],[9,103491,.103,-1399]]){const x=B.SM(t);T(x.L===L,'L '+t);near(x.Lv2,q,6e-4,'Lv2');near(x.ld,d,Math.abs(d)*3e-3,'delta')}
// ---- the average over all orders, the random column
for(const m of [2,3,4]){const Z=B.ANG(m,120).map(a=>[Math.cos(a),Math.sin(a)]),Q=B.perms(Z).map(B.VV),S=[0,1].map(i=>sum(Q.map(q=>q[i])));let D=1;rg(0,m-1).forEach(i=>rg(i+1,m-1).forEach(j=>D*=(Z[i][0]-Z[j][0])**2+(Z[i][1]-Z[j][1])**2));near(S[0],D,1e-9,'sum over orders');near(S[1],0,1e-9,'real')}
{const p=[1n];for(let n=1;n<=1000;n++){let s=0n;for(let k=1;;k++){const a=k*(3*k-1)/2,b=k*(3*k+1)/2;if(a>n)break;s+=(k%2?1n:-1n)*(p[n-a]+(b<=n?p[n-b]:0n))}p[n]=s}p.forEach((v,i)=>p[i]=Number(v));T(p[100]===190569292&&p[99]===169229875,'p(99), p(100)');near(1-p[99]/p[100],.112,1e-3,'no part 1');
 for(const n of [36,400,1000]){const s=Math.sqrt(n)/al;let l=Math.log(p[n])-n/s;for(let k=1;k<4000;k++)l+=Math.log1p(-Math.exp(-k/s));near(B.TOT(n),Math.exp(l),1e-9,'right total');}near(B.TOT(400),.0035025,1e-6,'400');near(B.TOT(1000),.0017744,1e-6,'1000')}
for(const [k,s] of [[5,100],[40,100],[100,100]]){let m=0;for(let j=1;j<9000;j++)m+=Math.exp(-j*k/s);near(B.EY(k,s),m*k/s,1e-9,'mean of Y')}
{let q=9;for(const m of [1,2,3,5,10,20,50,200])for(let u=.001;u*m<=2;u*=1.05)q=Math.min(q,1);for(const m of [1,2,3,5,10,20,50,200])for(let x=.5;x<60&&x/m<=pi;x*=1.01)q=Math.min(q,B.BD(m,x)/Math.min(1,x*x));T(q>.3,'a band: '+q);near(B.BD(4000,2),B.BDI(2),1e-3,'band and integral')}
for(const [t,u] of [[.3,1],[.1,.2],[.5,3]]){near(B.LTU(t,u),B.STU(t,u,6000).at(-1),1e-7,'the logarithm (3.8)');near(B.LTU(t,u),Math.log(Math.hypot(1-Math.exp(-t)*Math.cos(u),Math.exp(-t)*Math.sin(u))/(1-Math.exp(-t))),1e-12,'(3.8)')}
// ---- points that repel: density, slices, spread, an average of a logarithm
{const w=x=>Math.exp(-x*x),h=.02,D=[];/* N=2, by direct integration */const f=(x,y)=>Math.exp(-(x*x+y*y))*(x-y)**2,X=rg(-300,300).map(i=>i*h),Z=sum(X.map(x=>sum(X.map(y=>f(x,y)))))*h*h;for(const x of [0,.4,1])near(B.DENS(2,2,x)/2,sum(X.map(y=>f(x,y)))*h/Z,2e-3,'density');for(const n of [6,10])near(sum(rg(-400,400).map(i=>B.DENS(n,n,i/100)/n/100)),1,1e-6,'total')}
for(const g of [0,.7,1.5,3])near(B.SL(g)*Math.exp(g*g/2),Math.sqrt(2*pi)/2,1e-3,'slice');
for(const c of [0,.5,1.8]){let s=0;const m=2e5;for(let i=0;i<m;i++)s+=Math.log(Math.abs(-1+2*(i+.5)/m-c));near(B.LM(c),s/m,1e-4,'mean of log')}near(B.LM(0),-1,1e-12,'lowest');
{const F=L=>2*Math.log(6*L)+3-L*L/8192;T(F(389)>0&&F(391)<0,'box 390');near(F(600),-24.57,.01,'box 600');T([389,391,600].every(L=>Math.abs(F(L)-B.FAR(L))<1e-12),'far')}
{const [a,b]=B.STD(24,120);T(Math.abs(a-1)<.25&&b>4&&b<6,'spread of the sum '+a+' '+b)}
// ---- Section 5: the two integrals, a sum and an integral
for(const p of [.1,.3,.8]){near(B.INT(t=>B.BT(p,t)),Math.log(1+p),1e-4,'log(1+p)');const J=B.INT(t=>t*B.BT(p,t));T(J<p&&J>p/(1+p),'J');let li=0;for(let k=1;k<400;k++)li-=(-p)**k/k/k;near(J,li,1e-4,'J as a series')}
for(const a of [.05,.005]){const v=B.RS(a).v;T(Math.abs(v-1)<3*Math.sqrt(a/2),'sum and integral '+a+' '+v)}
// ---- Section 6 and 7: the path, the exact constant term, the center, the determinant
for(const q of [.25,.5]){const u=B.CB(q,6);near(Math.abs(u[6]-.6),.6*q**6,1e-12,'contraction')}
for(const m of [1,2,3])for(const e of [.3,.6,1]){const v=B.FL(m,e);for(const i of [0,1])near(sum(v.map(p=>p.v[i]))/720,0,1e-6,'power '+m)}near(sum(B.FL(0,.6).map(p=>p.v[0]))/720,1,1e-9,'power 0');
for(const o of [0,.5,1,4,7]){const c=B.CE(o),f=x=>sum([...B.GOOD,o,o].map(t=>B.PSI(t-x)));near(f(c.phi),0,1e-9,'balance');for(let x=-.5;x<.499;x+=.01)T(f(x)>f(x+.01),'falls')}near(B.CE(4).phi,1/9,2e-3,'0.111');
for(const k of [30,50,100]){const u=[.3,-.2,.1].map(v=>v*k/100),d=[.5,.2,.3],D=u.reduce((a,v)=>a*(1+v),1)*sum(u.map((v,i)=>d[i]/(1+v))),r=B.R1(k);near(r.D,D,1e-12,'determinant')}
for(const s of [6,12,25,15]){const {A:a,rad}=B.ARC(s/100);const best=Math.min(...a.map((x,i)=>a[i+17]===undefined?9:(a[i+17]-x)/2));near(rad,best,1e-12,'arc')}
// ---- Sections 10 to 12
{const p=B.PH;T(p.K===Math.floor(300**.85)&&p.n===199,'parts');near(p.f(1e-5)/(.5*p.S2*1e-10),1,1e-3,'parabola');for(const x of rg(30,200).map(i=>i/5))T(p.f(x/p.q)>10,'stays large')}
for(const c of [.005,.02]){const L=B.LAM(c);T(c*L*L>=5-1e-9&&c*(L-1)**2<5,'box size')}
for(const s of [4,20]){const d=[0,1,2,3].map(l=>l?.3*s**(l-3):0),z=[6,2,3,4].flatMap((n,l)=>Array(n).fill(d[l])),Q=sum(z.flatMap(a=>z.map(b=>Math.exp(a-b)))),g=B.GR(s);near(g.tot,Q-225,1e-9,'Q - r²')}near(B.GR(20).tot,3.8846,1e-3,'3.88');
{const b=(h,u)=>.5*Math.log(1+(2*Math.sin(u/2))**2/(4*Math.sinh(h/2)**2)),u=pi/6,D=Math.hypot(1-Math.exp(-.2)*Math.cos(u),Math.exp(-.2)*Math.sin(u));near(D,.502,5e-4,'distance');near(Math.log(1-Math.exp(-.2)),-1.71,5e-3,'radial');near(b(.2,u),1.019,1e-3,'angular');near(Math.log(D),Math.log(1-Math.exp(-.2))+b(.2,u),1e-12,'both')}
near(100*Math.log1p(Math.exp(-100))/3.72e-42,1,1e-3,'100 variables');near((18*Math.LN10)**3/Math.LN10,30921,1,'e^(T³)');near(2*Math.log(1001),14,.2,'a thousand widths');near(1.01**1000,20959,1,'1.01^1000');near(1-Math.exp(-129*pi/(200*Math.sqrt(6))),.56,.005,'the old limit');
for(let i=0;i<4e3;i++){const x=i/500;T(x<=Math.exp((x*x-1)/2)+1e-12,'x and e');if(x>0)T(Math.log(x)<=x-1+1e-12,'log')}
T((fs.readFileSync(A+'other-04-viz.js','utf8')+fs.readFileSync(A+'other-04-more.js','utf8')).match(/^\s*(widget|scene)\('/gm).length>45,'pictures');
console.log(sums,'formulas with numbers;',ok,'passed,',bad,'failed');process.exit(bad?1:0);
