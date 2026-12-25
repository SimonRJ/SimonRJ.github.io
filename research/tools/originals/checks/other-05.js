// Checks for the page on the 1/3–2/3 conjecture: node research/tools/originals/checks/other-05.js
// It runs the calculating part of the page's own pictures file, tests the examples of the notes by complete enumeration,
// and repeats the rational tests of Sections 2.4 to 2.6 in ordinary decimal numbers. It does not run the paper's own programs.
const fs=require('fs'),path=require('path');global.window={};const nul=()=>{};const S0=(n,s)=>{(window.paperScenes=window.paperScenes||{})[n]=s};
const src=fs.readFileSync(path.join(__dirname,'../../../../assets/papers/other-05-viz.js'),'utf8'),G=new Proxy({},{get:()=>()=>({})});
new Function('window','W','document',src)(window,{widget:nul,clip:nul,scene:S0,steps:nul,lesson:nul,make:()=>({}),painter:()=>G,col:x=>x},{});
const O=window.OTHER05,{ex,wd,cset,ideal,pos,prob,rk,free,g0,HF,GX,LATE,CH,Br,WRD,sum,span}=O;let ok=0,bad=0;const T=(c,m)=>{c?ok++:(bad++,bad<20&&console.log('BAD',m))},near=(a,b,e=1e-9)=>Math.abs(a-b)<=e*Math.max(1,Math.abs(b));
let seed=7;const rnd=n=>(seed=(seed*1103515245+12345)%2147483648,Math.floor(seed/2147483648*n)),t=1/3,c=2/3;
const best=w=>{const L=ex(w);return Math.max(0,...free(w).map(([a,b])=>{const p=prob(L,a,b);return Math.min(p,1-p)}))};
// every order given by a word of closed sets, up to six labels
const words=[];const grow=(w,n)=>{words.push(w);if(w.length<n)for(let v=0;v<2**w.length;v++)if(ideal(w,v))grow([...w,v],n)};grow([0],5);
for(let i=0;i<300;i++){let w=[0];while(w.length<6){const C=span(2**w.length).filter(v=>ideal(w,v));w.push(C[rnd(C.length)])}words.push(w)}
const count=w=>ex(w).length,drop=(w,S)=>{const K=span(w.length).filter(i=>!S.includes(i+1));return K.map(i=>K.reduce((a,j,q)=>a|(w[i]>>j&1)<<q,0))};
for(const w of words){const n=w.length,L=ex(w),h=rk(w);T(near(sum(h),n*(n+1)/2),'sum of ranks');if(free(w).length)T(best(w)>=1/3-1e-12,'small orders have a good question '+w);
 for(let i=1;i<=n;i++){const D=cset(w[i-1]),up=span(n).map(v=>v+1).filter(v=>w[v-1]>>(i-1)&1),M=sum(L.map(l=>Math.max(0,...D.map(v=>pos(l,v)))))/L.length,S=sum(L.map(l=>up.length?Math.min(...up.map(v=>pos(l,v))):n+1))/L.length;T(near(2*h[i-1],M+S),'insertion rule');
  const direct=L.filter(l=>pos(l,i)===Math.max(0,...D.map(v=>pos(l,v)))+1).length;T(direct===(n>1?count(drop(w,[i])):1),'directly after the last predecessor')}
 const m=span(n).map(i=>i+1).filter(i=>!w[i-1]);for(const a of m)for(const b of m)if(a!==b)T(L.length*(n>2?count(drop(w,[a,b])):1)>=count(drop(w,[a]))*count(drop(w,[b])),'rivals');
 for(const [a,b] of free(w)){const N=span(2*n-1).map(i=>L.filter(l=>pos(l,b)-pos(l,a)===i-n+1).length);for(const s of [1,-1]){const R=span(n).slice(1).map(d=>N[n-1+s*d]);for(let i=1;i+1<R.length;i++)T(R[i]**2>=R[i-1]*R[i+1],'log-concave distances')}T(N[n]===N[n-2],'neighbours change places')}}
// numbers in Sections 1 and 2
{const w=wd('0,0,1,1,7'),L=ex(w),h=rk(w);T(L.length===11&&h.map(v=>v.toFixed(2)).join()==='1.27,2.36,3.00,3.64,4.73'&&near(best(w),4/11)&&near(best(wd('0,0,1')),1/3)&&near(best(wd('0,0,1,3')),2/5)&&count(wd('0,0,1,3'))===5&&count(drop(w,[3]))===5,'five points');T(L.filter(l=>l[0]===1).length===8&&ex(drop(w,[2])).every(l=>l[0]===1),'8 of 11')}
T(near(3/11,.2727,1e-4)&&near((5-Math.sqrt(5))/10,.2764,1e-4)&&near((2/3)**10,.0173,1e-3)&&near(2.35301/.0938,25.09,1e-3)&&2.36/.0938<25.2&&25.2+1.5+1.8<29,'introduction');
T(near((.9265*3.65+.0735*1.5-.387)/1.0735,2.892,1e-3)&&(1.5+5.8)/2===3.65&&near(g0(4,9),1.3425)&&near(.44+.0938*9,1.2842),'bounds for y');
for(let i=0;i<4000;i++){const a=1+rnd(90)/10,b=1+rnd(90)/10,x=(5+rnd(90))/100,k=Math.min(a,b);T(near((a+b)*k-k*k,a*b,1e-9),'area');T(a*a/x+b*b/(1-x)>=(a+b)**2-1e-9,'two squares');const B=rnd(112)/1000,s=rnd(300)/1000,p=rnd(334)/1000;T(HF(B,s)<=.5/(1-s)+1e-12&&HF(B,s,p)<=HF(B,s)+1e-12,'earlier neighbour')}
for(let i=0;i<4000;i++){const M=.05+rnd(95)/100,a=.02+rnd(40)/100;for(const s of [1,2]){let r=M,m=0,d=s;while(r>1e-12){const v=Math.min(a,r);m+=v*d++;r-=v}T(m>=(2*s-1)*M/2+M*M/(2*a)-1e-9,'near distances')}
 const p=.05+rnd(28)/100,k=rnd(5),f=p/(k+1)*(1+rnd(99))/100,q=(p-(k+1)*f)/(p-k*f);let S=0,E=0,v=f;for(let j=1;j<4000;j++){S+=v;E+=v*j;if(j>k)v*=q}if(q<.995)T(near(S,p,1e-6)&&near(E,p*p/f-k*(p-(k+1)*f/2),1e-4),'flat, then geometric '+[p,f,k])}
T(near(.33**2/.06,1.815)&&near(2*(.33-.09),.48),'example of the row');
for(let l=0;l<=100;l+=5)for(let i=1;i<200;i++){const b=(c-Math.sqrt(2*(1+l/100))*t),x=Math.min(1/9,b)*i/200,e=1e-4;if(x-e>0&&x+e<Math.min(1/9,b)){const F=x=>GX(x,l/100,0);T(F(x-e)+F(x+e)-2*F(x)<=1e-12,'bends downwards')}}
for(let i=0;i<=1000;i++){const n=8/9+i/9000,[A,B]=LATE(n);for(let q=66;q<=154;q++)T(A-B*q/100<=1.3758-.3295*q/100+1e-12,'equation (3) '+n)}
T(near(Math.log(1.602),.47125,1e-4)&&2*Math.log(1.602)+2-1.602<2*Math.log(2)&&near(1.5*(1+1/9/(6.5*c)),1.538,1e-3),'numbers of 2.3');
// the tests of Sections 2.4 to 2.6
const X0=1.5,Y0=2.9,s0=.6666,cmp=(m,L,above,k=0)=>{const K0=m+2.8-X0,M=(m+1.967)/c,G0=L-Y0,S=v=>{const a=c-1/v;return Math.min((1-a)**2,(1-a)/(1+a*G0/2))};let b=0,s=0,l=1;if(!above){b=t/(1+c*G0);l=.4;const v0=L-X0+s0;s=S(Math.max(v0,2*(L-X0)*(1-S(v0))))}const R=k?k*Math.max(t/2,t-(k+1)/(4*(L-X0))):0,ch=(1.3758*K0-(K0-.44)/1.0938)/.3295;let w=9;for(const x of [0,b])for(const mu of [0,M,...(ch>0&&ch<M?[ch]:[])]){const d=(c-x)**2/2-t*t,g=.5*(x+Math.sqrt(Math.max(0,2*d-2*l*t*t)))**2-l*t*(1-x)/(1-s);w=Math.min(w,L-(X0+(Math.min((K0-.44)/1.0938,1.3758*K0-.3295*mu)-t-R-mu*g)/(1+l)-x))}return w};
const I=(h,R)=>(h+.44-.0938*R)/.9062,g=(h,R)=>.44+.0938*(h-R),F=j=>s0*j,pm=m=>c/(m+1.967),R=[],put=(...a)=>R.push(cmp(...a));
for(let m=19;m<30;m++){put(m,m-2.8,0);put(m,m-2.8,1)}T(near(Math.min(...R),.237,1e-2)&&cmp(18,15.2,0)<0,'labels from 19 on');
for(const [n,A] of [[7,8.65],[8,9.3]])for(let m=Math.max(9,n+1);m<19;m++){put(m,A+F(m-1-n),0);put(m,A+F(m-1-n),1)}
for(const [n,A] of [[7,7.91],[8,8.56],[9,9.26]])for(let m=Math.max(9,n+1);m<19;m++){const u=m-1;for(let j=n+1;j<=u;j++){const J=I(A+F(j-1-n),Y0);if(j===u)put(m,J,0);else for(const a of [0,1])put(m,J+g(J,Y0)+F(m-j-2),a)}if(u===n)put(m,A,1);else{put(m,A+F(m-1-n),1,1);put(m,I(A+F(m-2-n),3.4),1)}}
T(near(I(7.91,2.9),8.914,1e-3),'example for I');
for(let m=10;m<19;m++){const A=8.63+14*pm(m)*(c-pm(m)),u=m-1,L=Math.max(m-2.8,A+F(m-10)),J=(j,r)=>I(A+F(j-10),r),Lj=(j,r)=>J(j,r)+g(J(j,r),r)+F(m-j-2),U=(j,r)=>I(j===u-1?J(j,r):J(j,r)+g(J(j,r),r)+F(m-j-3),Y0);if(m>16)put(m,m-2.8,1);else put(m,L,1,3);
 for(let j=10;j<u;j++){if(m<17){put(m,Lj(j,Y0),1);put(m,Lj(j,5.1),1)}put(m,Math.max(Lj(j,Y0),Math.min(U(j,Y0),2*J(j,Y0)-Y0)),0);put(m,U(j,3.65),0)}
 if(m>10){if(m<17){put(m,I(A+F(m-11),3.4),1);put(m,I(A+F(m-11),6.8),1,1)}const B0=(Y0-1)*(2*Y0-1)/(L-X0),V0=(m+2.36+.0938*X0)/1.0938;put(m,2*(A+F(m-11)-(Y0+V0+B0)/4+1/6),0);if(m===12)T(near(L,10.377,1e-3)&&near(B0,1.027,1e-3)&&near(V0,13.257,1e-3)&&near(J(10,Y0),10.165,1e-3),'m = 12')}}
R.forEach((v,i)=>T(v>0,'test '+i));T(near(Math.min(...R),.00042,1e-5),'smallest reserve');console.log(R.length+' tests of Section 2, smallest reserve '+Math.min(...R).toFixed(6));
for(let m=9;m<=18;m++)T(pm(m)*(c-pm(m))>.021,'special start');T(pm(19)*(c-pm(19))<.021&&near(pm(18),.0334,1e-3)&&near(pm(9)*(c-pm(9)),.0368,1e-3),'0.021');
// Section 2.7: slots
for(let r=0;r<6;r++)for(let z=0;z<8;z++){let n=0,A=[];const rec=(a,l)=>{if(a.length===r){n++;A.push(a);return}for(let s=l;s<z;s++)rec([...a,s],s)};rec([],0);T(n===Br(r,z),'ways');T(z*Br(r,z)===(r+1)*Br(r+1,z)-r*Br(r,z),'rule for z');if(r){T(Br(r,z)===sum(span(r).map(k=>CH(r-1,k)*CH(z,k+1))),'other form');if(z)for(let k=1;k<=r;k++)T(near(sum(A.map(a=>k+a[k-1]))/n,k+k*(z-1)/(r+1)),'mean place')}}
for(let i=0;i<2000;i++){const C=[1+rnd(9),rnd(13)-6,rnd(10)],f=z=>C[0]+C[1]*z+C[2]*CH(z,2),D=[C[0]+C[1],C[1]+C[2],C[2]];for(let y=0;y<9;y++)T(f(1+y)===D[0]+D[1]*y+D[2]*CH(y,2),'split')}
T(152+258+1076+356+673===2515&&21714+21219+134010+22151+50258===249352,'table');
console.log(ok+' passed, '+bad+' failed');process.exit(bad?1:0);
