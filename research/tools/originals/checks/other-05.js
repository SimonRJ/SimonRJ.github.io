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
// ---- Section 3
const {LK,COV,T4,I4,G4,CAP4,R4,RUN,EP,TREE}=O;
for(let l=1;l<=40;l+=.01)T(Math.max(...span(60).map(k=>LK(k,l)))>=.49+.0986*l-1e-9,'red line '+l);
for(let k=0;k<12;k++)for(let l=1.1;l<20;l+=.1)T(LK(k,l-.05)+LK(k,l+.05)<=2*LK(k,l)+1e-12,'the family is concave');
const pair=(l,h,th,c0)=>{const s=1-th,c=c0||s*(1-2/3*Math.sqrt(2*s)),j=Math.floor(h),b=h-j,r=1+1/l,G=(l+b)*r**j+r**(j-1)/(6*l)*((1-b)**3+r*b**3),H=G-c*(r**j-1-j/l);return{c,G,H,s,I:h-(t*H-s*t*(2+(h-1)/l)+c*(2+2*t-t/l))/th,I1:h-s/2-t*(G-s)/th,k:c/th}};
{const a=pair(1,1.95,.68),b=pair(1.56,1.95,.68),mix=(p,l)=>.0735/p.k*p.I+(1-.0735/p.k)*LK(0,l);T(near(a.c,.149333,1e-5)&&near(a.G,4.1858,1e-4)&&near(a.H,a.G)&&near(a.k,.2196,1e-3)&&near(a.I,-.1515,1e-3)&&near(mix(a,1),.39282,1e-4)&&near(mix(b,1.56),.38745,1e-4),'example of the two lines')}
for(let i=0;i<20000;i++){const h=1.95+rnd(600)/100,th=.5+rnd(499)/1000,l=1.05+rnd(3000)/100,e=.04,F=x=>pair(x,h,th);const a=F(l-e),b=F(l),d=F(l+e);T(a.I+d.I-2*b.I<=1e-7&&a.I1+d.I1-2*b.I1<=1e-7,'the constants are concave');T(b.H-b.s*(2+(h-1)/l)+b.c*(2-1/l)>0&&b.G>b.s,'both factors')}
T(COV.length-1===511&&COV[0]===1&&COV[COV.length-1]===26&&near(.03+11/333,.063,1e-2)&&.6666*41>26&&near(.9*(1-.65/1.03),.332,1e-3)&&near(.65-1+2.0377544,1.6877544),'numbers of Section 3');
for(let i=0;i<4000;i++){const x=rnd(40)/10,y=rnd(40)/10,v=1+rnd(200)/10,A=v-x-.65,R=y+.65;if(A<=0)continue;let m=0;for(let q=0;q<=1;q+=.002)m=Math.max(m,Math.min(q*A,1-q*(x+.65),.62-q*(R+.236)));T(m<=Math.min(A/v,.62*A/(A+R+.236))+1e-12,'three lines')}
{const w=[0,0,1,1,3],h=rk(w),n=5,up=span(n).map(i=>{const q=n-1-i;return sum(span(n).map(j=>w[q]>=0&&(w[j]>>q&1)?2**(n-1-j):0))}),g=rk(up);T(span(n).every(i=>near(g[i],n+1-h[n-1-i])),'upside down')}
// ---- Section 4
{let all=[],none=0;for(let m=19;m<30;m++)for(const r of [0,2,3]){const v=T4(m,m-2.8,r);if(v==null)none++;else all.push(v)}T(none===10&&near(Math.min(...all),.256,1e-2),'33 tests');let n33=33;for(const n of [7,8,9])for(const row of [0,1])for(const [, ,v] of R4(n,row,CAP4[n][row])){n33++;if(v!=null)all.push(v)}all.forEach(v=>T(v>0,'Section 4'));T(near(Math.min(...all),.02212,1e-3)&&Math.min(...all)>.0221&&n33===394,'reserve of Section 4');console.log(n33+' tests of Section 4, smallest reserve '+Math.min(...all).toFixed(6))}
T(near((.9265*4.15+.0735*1.5-.387)/1.0735,3.3239,1e-4)&&near(I4(8.69),9.723,1e-4)&&near(G4(9.723),1.033,1e-3)&&31+114+139+452+10+226===972&&span(32).filter(v=>v&&ideal([0,0,1,1,7],v)).length===11,'numbers of Section 4');
// ---- Section 5
const orders=(S,k=S.length)=>{let F=0,G=0,H=0;const N=k+4,go=(q,i,used,at)=>{if(q===N){F++;G+=at[3]<at[2];H+=at[4]<at[3];return}if(i<k){const a=S[i];if(used[1]&&(!a[0]||used[4])&&(!a[1]||used[3])&&(!a[2]||used[2]))go(q+1,i+1,used,at)}for(const p of [1,2,3,4])if(!used[p]&&(p<3||used[1])){const u={...used,[p]:1};go(q+1,i,u,{...at,[p]:q})}};go(0,0,{},{});return[F,G,H]};
for(let i=0;i<1200;i++){const S=span(rnd(6)).map(()=>{const a=[rnd(5)>1,rnd(5)>1,rnd(2)>0];if(!a[0]&&!a[1])a[rnd(2)]=true;return a}),R=RUN(S),[F,Gg,H]=orders(S);T(F===R.F&&Gg===R.G&&H===R.H&&R.U*R.V===0,'the three counts');const {U,V,L}=R,B=Math.min(V,L),A=Math.min(U,L),J=-V*L+3*B*L-1.5*B*(B-1)-B;T(3*R.G-R.F===1-3*V+4*L+2*U*L+2*A+J&&(V<L?J>=0:J===L*(L+1)/2-L*(V-L)),'the rest J');T(near(3*R.H-R.F+(3*R.G-R.F)/2,4.5+4.5*V+3*L-3*U+1.5*(V*L+B+B*L-B*(B-1)/2)),'the combination')}
T(near((1+1.1/3)/3*(1.5+1.5*(1+1.1/3)/3+.11),1.0447,1e-3)&&near(4/9*9/4,1)&&4/13-1/12>.223&&near(8/13/26.691,.02306,1e-3)&&.4/(2*3.794-1)>.023&&4.974/.309<17&&.69*2.794+.31*4/3-1/6<2.18,'numbers of Section 5');
T(7/12+.05/.47<.69&&near(2*sum(span(4).map(i=>(3/13)**(2*i+1)/(2*i+1))),.470003,1e-5)&&2*sum(span(4).map(i=>(3/13)**(2*i+1)/(2*i+1)))<Math.log(1.6),'equation (7)');
{const w=[0,0,1,1,7],E=11;T(EP(w,1)===8&&EP(w,3)===3&&EP(w,5)===3,'starts');for(const w of words.slice(0,400)){const n=w.length;for(let J=0;J<2**n;J++)if(ideal(w,J)){const s=n,W=EP(w,J);const nx=span(n).filter(i=>!(J>>i&1)&&(w[i]&J)===w[i]);T(J===2**n-1||W===sum(nx.map(i=>EP(w,J|1<<i))),'equation (9) without outsiders')}}}
T(TREE.first[1].map(x=>x[1]).join()==='6,20,86,175,188'&&sum(TREE.second[1].map(x=>x[1]))===853&&16===7+9&&190===169+21&&558===555+3,'the two searches');
for(let z=0;z<16;z++)for(let r=1;r<7;r++)for(let k=1;k<9;k++)T(CH(z,r)<=(r+1)/(2*k)*CH(z,r+1)+(k+1)/(2*r)*CH(z,r-1)+1e-9,'payment');
T(CH(21,10)===352716&&352716<2**22&&62+Math.log2(12)+22+12<127,'sizes');
{const C=[3,1,2,4,1,2],g=q=>sum(C.map((v,i)=>i+1>q?(i+1-q)*v:0));T(g(1)===31&&g(3)===12&&g(2)===21,'tail sums');for(let i=0;i<500;i++){const c=span(7).map(()=>rnd(9)-3),g=q=>sum(c.map((v,i)=>i+1>q?(i+1-q)*v:0)),p=rnd(5),r=rnd(7-p),U=sum(c.slice(p,p+r)),V=sum(c.slice(p,p+r).map((v,i)=>v*(i+1))),R=sum(c.slice(p+r));T(V+(r+1)*R===g(p)-g(p+r+1),'second factor')}}
/* Sections 6 to 9 */
{const {STAT,BIS,TIGHT,NCMP,NINE,CAPS,CV,STARTS}=O;
for(let i=0;i<300;i++){const v=span(7).map(()=>rnd(9)-4),n=7,t=s=>sum(v.map((x,i)=>i+1>s?(i+1-s)*x:0));let p=rnd(4),a=0;const r0=p;while(p<n){const r=1+rnd(n-p);a+=t(p+r+1)-t(p+1);p+=r}T(a===-t(r0+1),'telescope')}
const rw=n=>{const w=[0];while(w.length<n){const C=span(1<<w.length).filter(v=>ideal(w,v));w.push(C[rnd(C.length)])}return w};
let cnt=0;for(let i=0;i<160;i++){const w=rw(4+rnd(3)),n=w.length;if(ex(w).length>300)continue;for(const [a,b] of free(w).flatMap(([a,b])=>[[a,b],[b,a]])){const s=STAT(w,a,b);if(s.p>1/3+1e-12)continue;cnt++;const G=s.W-s.H,e=1e-9;
if(s.inn){T(s.H<=1/(3*s.a)+s.mu/9-s.m/6+e&&s.H<=4/(9*s.a)-s.m/6+e,'(14)');T(G>=1/(9*s.a)+1/3+s.m/6-e,'(15)');T(G>=Math.max(2/3+s.m/2,s.H/4+1/3+5*s.m/24)-e,'(16)');T((s.m+1)*s.a<=s.p+e,'(m+1)a')}
if(s.B<(2-Math.SQRT2)/3)T(G>=1/3+s.B+((2/3-s.B)**2/2-1/9)/(4/9-s.B/3)*(s.H+s.B)-e,'(17)');
if(s.D.length&&s.B<=1/3)T(G>=1/3+(1-3*s.B)/(4-3*s.B)*(s.H+s.B)-e,'(18)');
s.dist.forEach((v,j)=>{const d=j-n+1;if(d>0){T(v-s.early[j]<=s.a+e,'cap a');if(d===1)T(s.early[j]===0,'distance two')}})}}T(cnt>100,'pairs '+cnt);
for(const [k,N] of [['none',339],['five',1537],['six',1421]]){const r=BIS(k,20000);T(r.left===0&&r.done.length===N,'boxes '+k+' '+r.done.length)}
T(near(1/(2*6.794-5),.11644,1e-4)&&near(1/(2*7.794-5),.09445,1e-4),'g');
T(near(CV.a[2](0),.001594,1e-3)&&near(CV.a[2](.1),936877/37500000)&&near(CV.b[2](.12),12256319/62500000),'end values');
T(near(.7*10+2.724+.96,10.684)&&near(.3*15.82-2.794+.7+.072,2.724,1e-6),'constants');
for(const [k,m] of [['six',.02713],['a',.08201],['b',.07057],['c',.01809]]){let c=0,lo=9;const N={six:28}[k]||32;for(let y=11;y<=30;y++)for(let i=0;i<N;i++)TIGHT(k,y,i).forEach(o=>lo=Math.min(lo,o[1]-o[2]));T(Math.abs(lo-m)<1e-5,'smallest '+k+' '+lo);T(NCMP(k)===(k==='six'?5549:6309),'number '+k)}
{let lo=9;for(let y=10;y<=30;y++)for(let i=0;i<85;i++)NINE(y,i).forEach(o=>lo=Math.min(lo,o[1]-o[2]));T(lo>.01&&Math.abs(lo-.01068)<1e-5,'nine '+lo);let c=0;for(let y=10;y<=30;y++)c+=(y===10?1:1)+1+85*(y-1-9);T(c===17892,'nine count '+c)}
T(CAPS([0,0,1,1,7,3,31,23,95,127],1688,2800,3200).C.join()==='1500,2800,4094,5094,6688,7444,8688,9688,10688,11688','caps of 13.4');
for(const [q,[a,b]] of [['12',[4,3]],['13',[3,2]]])for(const s of ['0,0,1,1','0,0,1,1,3','0,0,1,1,2','0,0,1,1,5','0,0,1,1,9','0,0,1,1,7','0,0,1,1,3,15','0,0,1,1,7,7']){const w=s.split(',').map(Number),L=ex(w),pr=f=>L.filter(f).length/L.length,S=STARTS[q];L.forEach(l=>{const h=S.filter(x=>x[1](l,w)).length;T(h<=1&&(!h||pos(l,a)<pos(l,b)),'starts')});
const cond=(f,g)=>{const A=L.filter(g);return A.length?A.filter(f).length/A.length:0},r=pr(l=>l[0]===1),A1=l=>l[0]===1,A12=l=>l[0]===1&&l[1]===2,u=cond(l=>l[1]===2,A1),v=cond(l=>l[1]===3,A1),W=cond(l=>l[1]===4,A1),v2=cond(l=>l[2]===3,A12),w2=cond(l=>l[2]===4,A12),e=1-v2-w2,p43=pr(l=>pos(l,4)<pos(l,3)),p32=pr(l=>pos(l,3)<pos(l,2)),S4=cond(l=>l[2]===4,l=>l[0]===1&&l[1]===3),k4=1-u*w2/W-cond(l=>l[2]===3,l=>l[0]===1&&l[1]===4);
T(p43>=r*W+(1-r+r*u+2*r*u*e)*w2-1e-9,'(12) '+s);T(p32>=r*v*(1+S4*(1+k4))-1e-9&&r*v*(1+S4*(1+k4))>=r*v*(1+W*(1+u+W)-u*w2)-1e-9,'(13) '+s);T(near(pr(l=>l[0]===2),1-r)&&near(r*u,pr(l=>l[0]===2&&l[1]===1)),'swap');T(rk(w)[0]<=1+(1-r)**2/(r*u)+1e-9&&rk(w)[1]<=1+r*(1+(v*v/v2+W*W/w2)/u)+1e-9,'h1 h2 '+s)}
T(24+11===35&&2+22===24&&22+224+5===251,'rows');}
/* Sections 10 to 13 */
{const {IDL,MINI,EXC,NUMS,LEV,PEN,THIRD,OCC,W13,C13,V13,CAPS,TIGHT,CV}=O,W=s=>s.split(',').map(Number),G=(s,x)=>MINI(IDL(W(s)).filter(v=>![...x].some(e=>EXC[e][1](v)))).join();
T(Math.abs(Math.min(...[7,8].flatMap(n=>[0,1].flatMap(r=>THIRD(n,r).map(x=>x[1]))))-.0005111443)<1e-9,'10.1 smallest');[7,8].forEach(n=>[0,1].forEach(r=>THIRD(n,r).forEach(x=>T(x[1]>0,'10.1'))));
T(G('0,0,1,1,3,7,15,31','1')==='2,5,9'&&G('0,0,1,1,5,15,31,31','123')==='5,9'&&G('0,0,1,1,7,31,23,63,63','12')==='3,5,9'&&G('0,0,1,1,3,7,15,31,39','15').split(',').filter(v=>v!=='7').join().startsWith('2,'),'gates');
const nx=s=>IDL(W(s)).filter(v=>v!==1);T(nx('0,0,1,1,7').join()==='2,3,5,7,9,11,13,15,23,31','ten sixth codes');
let all=0,ins=0;for(const a of [23,31])for(const [r,t] of [[95,127],[127,95]]){const A=nx('0,0,1,1,7,3,31,'+a+','+r+','+t);all+=A.length;ins+=A.filter(v=>!(v&~31)).length}T(all===124&&ins===40,'eleventh codes');
T(nx('0,0,1,1,7,3,31,31,95,55').filter(v=>v&~7).length===29&&nx('0,0,1,1,7,3,31,31,95,63').filter(v=>v&~7).length===28,'57');
LEV.forEach(([n,v,a,b,l])=>T(v===a+b+l,'levels'));T(35+5+3+9+36===88&&1330+13+7===1350&&1674+12===1686&&5+1300+14===1319&&9+139===148,'counts');
T(sum(NUMS.rows[1].map(r=>r[1]))===18453&&sum(NUMS.orders[1].map(r=>r[1]))===6367455&&sum(NUMS.leaves[1].map(r=>r[1]))===19052542&&sum(NUMS.sevrows[1].map(r=>r[1]))===3641,'tables');
T([1,2,3,4,5,12].map(OCC).join()==='1,2,5,14,42,208012','fillings');
/* the bounds of 10.3, 11, 12.1, 13.1, 13.3 reach the bound that always holds at the end of their interval */
[['r2',.10,9],['e',.10,9],['t2',.11,9],['t3',.11],['a7',.10,9],['an',.12,9],['q3',.15],['s',.15,10]].forEach(([k,b,m])=>{for(let j=8;j<=(m||10);j++)T(PEN[k][1](j,b)>=PEN[k][2](j)-1e-9,'penalty '+k+j)});for(let j=8;j<=11;j++){T(.7*j+2.325+1.2+17*.15>=j+1.688&&.7*j+2.625+1.2+15*.15>=j+1.688,'q large')}
T(near(CV.c[2](0),.0014913333,1e-6)&&near(CV.c[2](.11),.0293776973,1e-6)&&near(CV.d[2](0),.000512,1e-6)&&near(CV.d[2](.15),.31172684,1e-9),'ends 12, 13');
const A=1.0938;T(near(.8*(13.248/A-1/3)-1/6,9.2561894,1e-6)&&9.2561894<9.257&&1-.8/A<.269&&near(9.26-.269,8.991),'type d line');
T(near((1.5+6.794)/2,4.147)&&near(6.3+3.732,10.032)&&Math.abs(2.625-.3*((2.625+.228+1.688)/.3)+1.688+.228)<1e-12,'constants');
/* the worked certificate of 13.4 by a separate recursion */
const F=z=>{const M=new Map(),go=(S,e)=>{if(S===1023)return[1n,0n];const k=S+1024*e;if(M.has(k))return M.get(k);let n=0n,s=0n,r=e+1;for(let i=0;i<10;i++)if(S>>i&1)r++;for(let i=0;i<10;i++)if(!(S>>i&1)&&(W13[i]&S)===W13[i]&&e<(i===1?1:1+z)){const [a,b]=go(S|1<<i,e);let q=162*3*(1000*r-C13[i]);if(i>=4)q+=V13[i-4]*(S>>(i-1)&1?-1000:2000);if(i===9)q+=12750*3*(1000*r-8991);if(i===6)q-=12750*807*r;n+=a;s+=b+a*BigInt(q)}if((S&2)&&e<z){const [a,b]=go(S,e+1);n+=a;s+=b}M.set(k,[n,s]);return[n,s]};return go(0,0)};
T(F(0)[0]===520n&&F(0)[1]===4886964160n&&F(1)[0]===4574n&&F(1)[1]===201314062892n,'13.4 values');let D=span(11).map(z=>F(z)[1]);const co=[];while(D.length){co.push(D[0]);D=D.slice(1).map((v,i)=>v-D[i])}
T(co.join()==='4886964160,196427098732,1352159672152,4442201604780,8686086921320,11032929996140,9422777244192,5413992320692,2020534685800,444964830280,44070363000','13.4 coefficients');}
/* Appendix A: small orders, the tables, and the numbers of the notes */
{const {STP,EVA,RA,LJ,OFF,WORST,GRID,EXS,UPS}=O,q=.333334,E=1e-9;
for(const w of words.filter((w,i)=>w.length>1&&(w.length<5||i%7===0))){const n=w.length,L=ex(w),N=L.length,S=w.map((_,i)=>STP(w,i));S.forEach((s,i)=>{T(near(s.a,s.a2),'A.2.1 '+w);T(near(s.w,s.ws)&&s.w>=(1+1/s.a)/2-E,'A.2.2 '+w)});
 for(let m=1;m<2**n;m++){const I=span(n).filter(i=>m>>i&1);if(I.every(i=>I.every(j=>i===j||(!(w[i]>>j&1)&&!(w[j]>>i&1)))))T(sum(I.map(i=>S[i].a))<=1+E,'A.2 antichain '+w)}
 for(let x=0;x<n;x++)for(let y=0;y<n;y++){if(x===y||w[x]>>y&1||w[y]>>x&1||S[x].h>=S[y].h)continue;const D=L.map(l=>pos(l,y+1)-pos(l,x+1)),B=j=>D.filter(v=>v===j).length/N,p=D.filter(v=>v<0).length/N,l=p/B(1),r=1+1/l,d=S[y].h-S[x].h;
  T(B(2)<=B(1)+B(3)+E,'b2 '+w);for(let j=1;j<n;j++){T(B(j)<=B(1)*r**(j-1)+E,'growth '+w);T(D.filter(v=>v<=j).length/N<=p*r**j+E,'A.3.1 '+w)}
  if(p<=q){T(d>=.49+.0986*l-E&&d>.6666,'A.6.1 '+w);T(d>=Math.max(.387+.0735*(S[x].w+S[y].w),.44+.0938*Math.max(S[x].w,S[y].w)),'A.7.1 '+w);for(let j=0;j<7;j++)T(d>=LJ(j,l)-E,'L_j '+w)}}}
const V=[[.387450,.440466],[.387079,.447378],[.387187,.458391],[.387158,.440754],[.387026,.440196],[.387178,.442825],[.387054,.448729],[.387044,.440048],[.387138,.442499],[.404945,.457672]];
RA.forEach((R,i)=>{const a=EVA(R[0],R),b=EVA(R[1],R),s=1-R[3];[0,1].forEach(k=>{const v=Math.min(a[k],b[k]);T(v>=V[i][k]-1e-9&&v<V[i][k]+2e-6,'table A.7 row '+i+' '+v)});T(R[4]<=s*(1-2/3*Math.sqrt(2*s)),'c<=C '+i);T(i===0||R[0]===RA[i-1][1],'pieces')});
OFF.forEach(([a,b,c0,C0,C1,C2],i)=>{const z=(c0-a)/.0986,z0=Math.log(1+a/(1-b));T(1+a+b<=Math.exp(a)&&Math.exp(a)*q<=c0&&b-a/2+(a/12+1/8)*z0<0,'offset '+i);T(C0>=c0/(1+z)-1e-12&&C0<c0/(1+z)+2e-5&&C1>=z/(1+z)&&C1<z/(1+z)+1.1e-3&&C2<=(b+.49*z)/(1+z)&&C2>(b+.49*z)/(1+z)-1.1e-3,'constants '+i);
 for(let l=1;l<40;l+=.01){const m=a*l+b,k=Math.floor(m+1e-12),f=m-k,r=1+1/l;T(q*((1-f)*r**k+f*r**(k+1))<=c0+1e-12,'mean power '+i+' '+l)}});
for(let l=1;l<60;l+=.01){const m=.62*l+.236,k=Math.floor(m+1e-12),f=m-k,r=1+1/l;T(q*((1-f)*r**k+f*r**(k+1))<=.62,'0.62 '+l)}
T(near(sum(WORST.map(r=>r[3])),2.09301,1e-9),'worst sum');for(let i=1;i<WORST.length;i++){const [j,v,x,f]=WORST[i];T(j===i&&x<=j,'worst '+i);if(f){const y=WORST[i-1][2],R=y+.7,A=v-x-.7;let u=Math.min(A/v,.62*A/(A+R+.236));OFF.forEach(r=>{u=Math.min(u,Math.max(r[3],.62-(.62-r[3])*(R+.236)/(r[4]*v-r[5]+.236)))});T(Math.abs(u-f)<6e-4,'worst term '+i+' '+u+' '+f)}}
for(let m=1;m<6;m++)for(let L=m;L<7;L++)for(let s=-6;s<7;s++){const {C,o}=GRID(m,L,s);if(!o)continue;const K=(m+L)/2,e=o/(m*L+o);T(sum([...C.values()].map(v=>Math.max(0,v-o)))===(m-o)*(L-o),'hill');T(near(2*(1-(K+1)*e)-(1-e)*(1-o*o/m/L),(m-o)*(L-o)/(m*L+o),1e-9)||m===o,'fraction')}
const w=[0,0,1,1],X=ex(w),I=7,lam={1:EXS(w,5)/EXS(w,7),2:EXS(w,3)/EXS(w,7)},Gm={1:0,2:0};X.forEach(l=>{let S=0;l.forEach(v=>{S|=1<<v-1;[1,2].forEach(a=>{if(S>>a&1&&!w.some((u,j)=>S>>j&1&&u>>a&1))Gm[a]+=Math.min(lam[a],EXS(w,S&~(1<<a))/EXS(w,S))/X.length})})});T(near(lam[1],1/3)&&near(Gm[1],3/4)&&near(Gm[2],11/12),'Gamma example');
T(near(32*(1-q)**2/2+(1-q)/2-13*q,3.111087888896,1e-11)&&.07254*32+.5-1/52>2.802&&.07254*31+.5-1/52<2.8,'width 32');T(Math.log(.6191/q)>.6191&&(1-.6191)**2/2>.07254,'target');T(1+6/.3752<17&&.0938*200-.56>18.19&&Math.log(200/.66)<6,'W 200');T((2.18267+.56)/.0938<32&&(1.82604+.56)/.0938<26,'next runs')}
// Appendix B: counts, tables, the lemma for two first points, the records with stars, the gap curves and the constants of B.9
{const {C62,C44,T831,PJ,L8,M8,COEF,WDS,TAKE,NRC}=O,q=.334,r=1-q,L=(k,l)=>L8(k,l);
T(C62.length===62&&C44.length===44&&3+62+44===109,'109 systems');const C5=C62.filter(c=>c[0]===5),C6=C62.filter(c=>c[0]===6);T([2,3,4,5].map(k=>C5.filter(c=>c[1]===k).length).join()==='1,2,5,18'&&[2,3,4,5].map(k=>C6.filter(c=>c[1]===k).length).join()==='0,0,5,31','table of the 62');
T(sum(T831[2])===335&&sum(T831[3])===496&&335+496===831,'831');T(PJ.length===20&&PJ.every(p=>p[3]>=70259)&&Math.max(...PJ.map(p=>p[2]))===143,'20 cases');
let eq=0;for(const w of words)if(w.length>2){const X=ex(w),h=rk(w),m=span(w.length).map(i=>i+1).filter(i=>!w[i-1]);for(const b of m)for(const c1 of m)if(b!==c1)for(let a=1;a<=w.length;a++)if(a!==b&&a!==c1){const v=2*h[c1-1]+9*prob(X,b,a)+15*prob(X,c1,b);T(v>=15-1e-9,'B.4.1 '+w);if(v<15+1e-9)eq++}
 for(const y of m){const A=TAKE(w,y,1),K=sum(A.map(z=>z.K));T(K===X.length,'slots of y');T(near(sum(A.map(z=>z.K*(z.K+1)/2))/K,h[y-1]),'mean place of y');}}
T(eq>0,'equality in B.4.1 occurs');for(let s=1;s<9;s++)for(let R=s+1;R<40;R++){T(R+1+9/s+15*(s+1)/2/R>=15-1e-12,'case b first');T((s+1)*(R-6.5+9/s)/R>=-1e-12,'case c first')}T([[2,5],[3,5],[3,6]].every(([s,R])=>near(R+1+9/s+15*(s+1)/2/R,15)),'three equalities');
T(WDS([0,1],2).length===3,'three words');for(let a=1;a<20;a+=.25)for(const l of [1,1.7,3,6])T(L(2,l)<=2-4*q+1e-12,'L2 is largest at 1');
for(let l=1;l<9;l+=.01)T(Math.max(...span(12).map(k=>L(k+2,l)))>=.48+.0966*l,'line');for(let l=1;l<=2;l+=.001)T(Math.max(L(2,l),M8(l),L(3,l))>.66399,'one gap '+l);
for(let l=1;l<=2.35;l+=.001){T(Math.max(l<=1.15?2-q*(l+4-1/l)+.13:0,l>=1.15?M8(l):0,L(3,l))>.7,'first step');T(Math.max(l<=1.23?2-q*(l+4-1/l)+.19:0,M8(l),L(3,l))>.71||l>1.67,'second step')}
for(let l=1;l<=2.45;l+=.001){T(Math.max(l<=1.13?2-q*(l+4-1/l)+.122:0,M8(l),L(3,l))>.695,'four labels, first case');T(Math.max(l<=1.4?L(2,l)+.095:0,l>=1.4?M8(l):0,L(3,l))>.71,'four labels, second case')}
T(L(4,2.35)>.757&&L(4,2.87)>.757&&L(4,2.45)>.773&&L(4,3.04)>.773,'L4');T(1.743/(2.35**2+2.5*2.35+2)>.13&&1.727/(2.45+2.5+2/2.45)>.299&&.299/2.45>.122,'chances a and p');T(.68-L(2,1.06)<.0172&&1/(1-.0172/.299)<1.062&&2-q*(1.062+4-1/1.062)+.122>.745&&.695+.745+.66399>2.1,'l of the middle pair');T((1.598-.773)/q-1>1.47,'1.47');
const d=r*r/2-q*q,a=r**3/12/q;T(near(d,.110222)&&d>.247*(q+q*q)&&Math.abs(a-.0737)<5e-5,'d and a');const [cz,cm]=COEF(1.3432);T(cz<.67933&&cz>.6793&&cm>.000088&&cm<.000089,'0.67933');T(.6*r*r/4*(1+r/6)<.075&&.333-.075>=.258-1e-12,'0.258');T(.167*COEF(1.3432)[2]>.063&&.258*COEF(1.3432)[2]>.0974,'0.063');T((.67933*2.848-.0974+2.848)/(1-.67933)<15,'label 14');T(Math.log(1.3432)>.2950548267&&Math.log(1.3432)<.2950548269,'log');
for(let g=.01;g<=1/3;g+=.01)T(g/-Math.log(1-g)>=1-.6*g,'log factor');for(let u=.01;u<1;u+=.01)T(2*(u+(1-u)*Math.log(1-u))/u/u>=1+u/3-1e-9,'phi');
const kp=Q=>((1-Q)**2/2-Q*Q)/Q/(1+Q),kd=Q=>(1+Q+kp(Q)*(1+2*Q))/Q/(1+Q);T(near(kp(1/3),.25)&&near(kd(1/3),3.9375)&&kd(1/3)<4&&kd(.334)<4&&near((kp(1/3)-kp(1/3+1e-6))/1e-6,3.9375,1e-4),'kappa');T(4*9.8+2.5<43,'43');T(43*10000004e-30<1/(6000*140**7),'margin');
for(let R=1;R<8;R++)for(let z=1;z<12;z++){T(NRC(z+R-1,R)===sum(span(R).map(i=>NRC(R-1,i)*NRC(z,i+1))),'change of basis');for(const [A,B,C] of [[1,2,3],[-4,7,2],[5,-3,0]])T(near((A-B-R*C)*NRC(z+R-1,R)+(B+(R+1)*C)*NRC(z+R,R+1),NRC(z+R-1,R)*(A+(z-1)*B/(R+1)+z*C)),'block')}
T(near(.666+.5+5/2/.334,8.65102994,1e-8)&&9.37/1.092<8.65,'m = 7');T(near(sum(span(12).map(i=>(i+1)/(15.848/.666+i+1))),2.449,1e-3),'2.449')}
console.log(ok+' passed, '+bad+' failed');process.exit(bad?1:0);
