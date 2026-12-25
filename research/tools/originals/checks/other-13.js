// Checks for the page on sunflowers: node research/tools/originals/checks/other-13.js
// It runs the calculating part of the page's own pictures file, and tests the examples and inequalities in the notes by direct calculation.
const fs=require('fs'),path=require('path');global.window={};const nul=()=>{};const S0=(n,s)=>{(window.paperScenes=window.paperScenes||{})[n]=s};
const src=fs.readFileSync(path.join(__dirname,'../../../../assets/papers/other-13-viz.js'),'utf8'),G=new Proxy({},{get:()=>()=>({})});
new Function('window','W','document',src)(window,{widget:nul,clip:nul,scene:nul,steps:nul,lesson:nul,make:()=>({}),painter:()=>G,col:x=>x},{});
const O=window.OTHER13,{FAM,isSun,RUL,kind,semi,planar,box,nrm,dot,EQ,par,solve,vote,PAIRS,CODE,guard,sum,span,lg}=O;let ok=0,bad=0;const T=(c,m)=>{c?ok++:(bad++,bad<20&&console.log('BAD',m))},near=(a,b,e=1e-9)=>Math.abs(a-b)<=e*(1+Math.abs(b));let q=7;const rnd=k=>(q=q*48271%2147483647)%k;
const three=(L,f)=>{for(let a=0;a<L.length;a++)for(let b=a+1;b<L.length;b++)for(let c=b+1;c<L.length;c++)f(L[a],L[b],L[c])};
// Section 1: small families
for(const k of ['tri','blocks'])three(FAM[k][1],(a,b,c)=>T(!isSun([a,b,c]),k));T(FAM.tri[1].length===6,'six pairs');
{const t=FAM.tri[1],L=t.flatMap(a=>t.map(b=>[...a,...b.map(x=>x+6)]));let n=0;three(L,(a,b,c)=>{n++;T(!isSun([a,b,c]),'product')});T(L.length===36&&n===7140,'36 sets')}
{let best=0;const E=[];for(let a=0;a<8;a++)for(let b=a+1;b<8;b++)E.push([a,b]);const go=(i,L)=>{best=Math.max(best,L.length);for(let j=i;j<E.length;j++){let good=true;for(let a=0;a<L.length&&good;a++)for(let b=a+1;b<L.length&&good;b++)if(isSun([L[a],L[b],E[j]]))good=false;if(good)go(j+1,[...L,E[j]])}};go(0,[]);T(best===6,'M3(2) = 6 on 8 elements')}
const fac=n=>n<2?1:n*fac(n-1);for(let k=1;k<40;k++)T(k**k/fac(k)<=Math.exp(k),'colouring');T(near(6/27,.2222,1e-3)&&near(27/6,4.5),'k = 3');
T(near(81*lg(6)**2.5,870,1e-3)&&near(2000/Math.E,736,1e-3)&&near(1/432,.0023148,1e-4),'numbers of the introduction');
{let s=0;const R=[];for(let a=0;a<6;a++)for(let b=a+1;b<6;b++)for(let c=b+1;c<6;c++)R.push([a,b,c]);for(let j=0;j<729;j++){const C=span(6).map(i=>Math.floor(j/3**i)%3);s+=R.filter(t=>new Set(t.map(x=>C[x])).size===3).length}T(s===3240&&near(s/729,20*6/27),'colourings')}
// Section 2: words, prices
for(let it=0;it<3000;it++){const r=3+rnd(3),k=1+rnd(3),W=span(r).map(()=>span(k).map(()=>rnd(4))),cols=span(k).map(j=>W.map(w=>w[j]));if(cols.every(c=>kind(c)!=='partly repeated')){const d=new Set(W.map(w=>w.join())).size;T(d===1||d===r,'one word or r words')}}
for(let L=2;L<40;L++)for(let m=1;m<60;m++){const x=m*lg(L);T(Math.floor(x+1e-9)/m<=lg(L)+1e-9&&Math.ceil(x-1e-9)/m>=lg(L)-1e-9&&Math.ceil(x-1e-9)-Math.floor(x+1e-9)<=1,'squeeze')}
// Section 3: the placement, all columns for the rules
for(let c=0;c<256;c++){const C=span(4).map(i=>c>>2*i&3),R=RUL(C);T(R.some(x=>x[1]===2)===(kind(C)==='partly repeated'),'rules r = 4')}
for(let c=0;c<3125;c++){const C=span(5).map(i=>Math.floor(c/5**i)%5),[A,B,...Z]=C,f=(u,v,w)=>u!==v||v===w,keep=Z.every(z=>f(A,B,z)&&f(A,z,B)&&f(B,z,A))&&Z.every((y,i)=>Z.every((z,j)=>i>=j||f(y,z,A)));T(!keep||kind(C)!=='partly repeated','rules r = 5')}
for(let r=3;r<200;r++){const p=planar(r),t=1/(2*(r-1)),e=t*t/4;T(near(p.rho,1-2/(2+e))&&near(p.D,2+e)&&p.g2>e/p.D-1e-15&&p.g3>e/p.D-1e-15,'gaps '+r);for(let i=1;i<=r-2;i++)for(let j=i+1;j<=r-2;j++){const d=(j-i)/(r-1);T(d-t>=t-1e-12,'two satellites');if(r<12)T(near(semi([[t,0],[t,d]])+semi([[0,0],[0,d]])-semi([[0,0],[t,0],[0,d],[t,d]]),d-t),'rectangle')}}
T(near(planar(4).rho,1/289)&&near(planar(3).rho,1/129)&&near((1+Math.hypot(1/3,1/6)+Math.hypot(2/3,1/6))/2,1.0299,1e-4)&&near((Math.sqrt(1+4/36)-1)/2,.027046,1e-3),'r = 3 and r = 4');
for(let i=0;i<400;i++){const s=.01+rnd(200)/100,y=rnd(101)/100;T((Math.hypot(y,s)+Math.hypot(1-y,s)-1)/2>=(Math.sqrt(1+4*s*s)-1)/2-1e-12,'reflection')}
for(const [,A,B] of PAIRS){const I=A.filter(p=>B.some(x=>x.join()===p.join())),U=[...A,...B];T(semi(U)+semi(I)<=semi(A)+semi(B)+1e-9,'join and overlap')}
// Lemma 3.2: roots of unity
for(let c=1;c<9;c++)for(const L of [c+1,c+2])for(let m=0;m<=c;m++){let x=0,y=0;for(let s=0;s<L;s++){x+=Math.cos(2*Math.PI*(m-c)*s/L)/L;y+=Math.sin(2*Math.PI*(m-c)*s/L)/L}T(near(x,m===c?1:0,1e-9)&&Math.abs(y)<1e-9,'phases')}
// Section 4: the vector equation, with every solution of a small case, and the choice of the numbers
{const V=box(4,3),u=[1,2,2],H=V.filter(v=>nrm(v)===9);for(const k of new Set(V.map(v=>nrm(v)+'|'+dot(u,v)))){const Vu=V.filter(v=>nrm(v)+'|'+dot(u,v)===k);let n=0,wrong=0;Vu.forEach(a=>Vu.forEach(b=>{const g=u.map((x,i)=>x+b[i]-a[i]);if(H.some(h=>h.join()===g.join())){n++;if(a.join()!==b.join()||g.join()!==u.join())wrong++}}));T(n===Vu.length&&!wrong,'equation '+k);if(Vu.length<7)Vu.forEach(a=>Vu.forEach(b=>Vu.forEach(c=>{const g=u.map((x,i)=>x+b[i]+c[i]-2*a[i]);if(H.some(h=>h.join()===g.join()))T(a.join()===b.join()&&b.join()===c.join(),'three sources')})))}}
for(let l=1;l<12;l++)for(let b=l+1;b<4000;b+=1+Math.floor(b/40)){const {d,m}=par(b,l),K=2**(l-1),L=(K-1)*(2**d-1)+2,up=(b/d+7)*(d+l);T(m<=d+6&&d+6<=2**d&&1+m*(2**d-1)**2<=2**(3*d)&&d*(m-6)>=b&&(K<2||lg(L)<=d+l)&&m*lg(Math.max(2,L))<=up+1e-9&&up<=b+40*Math.sqrt(b*l),'numbers b = '+b)}
T(par(100,3).d===22&&par(100,3).m===11,'b = 100');
// Section 5: pairs of names
for(let b=1;b<7;b++)for(let x=0;x<2**b;x++)for(let y=0;y<2**b;y++){let n=0,w=0;for(let p=1;p<2**b;p++)if(Math.min(x,x^p)===Math.min(y,y^p)){n++;w=p}T(x===y?n===2**b-1:n===1&&w===(x^y),'one false match')}
for(let i=0;i<4000;i++){const g=(1+rnd(100))/100,l=1+rnd(8),b=1+rnd(3000),C=rnd(500)/100;T(C*Math.sqrt(b*l)<=g*b/2+C*C*l/(2*g)+1e-9,'root below line')}
for(const g of [.1,.3,1]){let s=0;for(let b=1;b<4000;b++)s+=2**(-g*b/2);T(near(s,1/(2**(g/2)-1),1e-9),'series')}
// masks and false ties: every column of five letters with two head bits and one or two tail bits (sample), all masks
for(let it=0;it<250;it++){const B=1+rnd(2),n=2**B,H=span(5).map(()=>rnd(4)),V=span(5).map(()=>rnd(n));let a=0;for(let c=0;c<n**4;c++){const m=span(4).map(i=>Math.floor(c/n**i)%n);if(new Set(V.map((v,i)=>v^m[H[i]])).size===1)a++}let s=0;for(let z=0;z<n;z++)s+=[0,1,2,3].reduce((p,h)=>{const t=new Set(V.filter((_,i)=>H[i]===h));return p*(t.size===0?n:t.size>1?0:1)},1);T(a===s,'false ties')}
{const r=solve([0,1,2,2,3],[2,1,3,3,2],1);T(r.join()==='3,0,2,2'.slice(0,3)+',2,3','Figure 3 '+r)}
for(let i=0;i<500;i++){const a=rnd(9),b=rnd(9),x=rnd(9),y=rnd(9);T(a*b-(a-x)*(b-y)===a*y+x*b-x*y,'expand');T(a*b-(a-a)*(b-y)===a*b,'one exact')}
// Section 7: counting, interpolation, the balance in Lemma 7.3, (12.3)
for(let c=0;c<64;c++){const B=span(6).map(i=>c>>i&1);for(let z=1;z<5;z++)T(B.reduce((p,b)=>p*(b?z:1),1)===z**sum(B),'count')}
for(let i=0;i<3000;i++){const l=rnd(200)/100,sg=(1+rnd(100))/100,W=1+l+sg+rnd(50)/100,d=rnd(500),w=[.2,.3,.5].map(x=>x*W);T(l*(d+1)+d+(2-sum(w))*d-2*d<=l-sg*d+1e-9,'balance');const r=(1+rnd(100))/1e4,al=r/40,u=rnd(100)/100*(1-r),t=rnd(1000),f=rnd(50);T(near(t-(u+al)*t+f-(1-r-u+r)*t,f-al*t,1e-6)&&near(t+2*f-(1-r+2*r)*t,2*f-r*t,1e-6),'(12.3)')}
// Section 8: the stores of the vote, every way to vote for up to nine voters and four letters
for(let n=1;n<10;n++)for(const p of [2,3,5]){let m=p;while(m<100*(n+1)**2)m*=p;const a0=Math.floor(n/2)+1,d=Math.floor((m-1)/a0)+1;for(let a=0;a<=n;a++)for(let b=0;a+b<=n;b++)for(let c=0;a+b+c<=n;c++){const t=[a,b,c,n-a-b-c],w=t.findIndex(x=>x>=a0);if(w<0)continue;T(t[w]*d>m-1&&t.every((x,i)=>i===w||x*d<=m-1)&&2*(m-1)-t[w]*d>=0,'winner')}const s=2*(m-1)-n*d+1;T(s>=m/(2*(n+1)),'rest')}
{const v=vote(5,[3,1,1]);T(v.m===4096&&v.d===1366&&v.a0===3&&8190-5*1366+1===1361&&near(lg(4096/1361),1.59,1e-3),'five voters')}
for(let m=2;m<9;m++)for(let a=0;a<60;a++){let e=a,z=0;while(e>=m){e-=m-1;z++}T((e===m-1)===(a>0&&a%(m-1)===0&&a>=m-1),'store');if(e===m-1)T(z===a/(m-1)-1,'power of z')}
for(const [p,m] of [[2,2],[2,4],[2,8],[3,3],[3,9],[5,5]])for(let s=0;s<4*m;s++){let P=[1];for(let i=0;i<s;i++)P=span(Math.min(m,P.length+1)).map(j=>((P[j]||0)+(j?P[j-1]||0:0))%p);T((P[m-1]||0)===(s%m===m-1?1:0),'change of basis')}
for(let a=1;a<5;a++)for(let i=0;i<300;i++){const X=span(a).map(()=>rnd(7)),x0=sum(X)/a;if(Number.isInteger(x0)){const e=sum(X.map(x=>x*x))-a*x0*x0;T(e===sum(X.map(x=>(x-x0)**2))&&(e===0)===X.every(x=>x===x0),'squares')}}
for(let s=1;s<200;s++)for(let a=1;a<9;a++)T(1+Math.floor((s-1)/a)===Math.ceil(s/a),'labels');
// Section 9: code words, wires, anchors
{const h=x=>-x*lg(x)-(1-x)*lg(1-x);T(h(1/8)<5/8,'entropy')}
for(let i=2;i<400;i++){const r=i<200?i+2:2**(i/10),H=lg(2*r),d=Math.ceil(12*H),t=10*d,gap=2*t-Math.sqrt(t*t-2*t+d)-Math.sqrt(t*t+d),m=2*d;T(gap>=.9-1e-9&&-d/4<=-3*H+1e-9,'wires');const ga=1e-5/(d*Math.sqrt(lg(2*m))),rho=ga/32;T(Math.sqrt(2*Math.PI)*ga*t*Math.sqrt(2*Math.log(2*m))<=1e-3&&rho<1e-3&&.9*ga/4.051>4*rho,'scale');for(const K of [0,5e-4,1e-3])for(const s of [rho,2*rho]){const D=2+K+2.05,ts=((1-s)*D)/2-2-K;T(D>=4.05&&D<=4.051&&ts>0&&ts<.03&&near((2+K+ts)/D,(1-s)/2),'anchors')}}
T(1+Math.sqrt(1+1.025**2)>2.4&&2.4/4.051>.56&&(2.05-2.001-.002*4.051)/2>0,'triangle');
for(let n=2;n<3000;n++)T((n-1)/16>=n/32&&n/256<=.25*n/64+1e-12,'balance of a split');
CODE.forEach((w,i)=>CODE.forEach((v,j)=>i<j&&T(w.filter((x,k)=>x!==v[k]).length>=6,'code')));
// Section 10 and 12
T(1-.002+.06>=1+.001+.05,'second test');T(near((255/256)**178,.498,1e-3)&&Math.floor(10/-lg(255/256))===1770,'depth');
for(let n=4;n<5000;n++){const D=x=>Math.floor(lg(x)/-lg(255/256)+1e-9),k=Math.floor(255*n/256);if(k>=2)T(D(k)<=D(n)-1,'shrinks')}
for(let i=0;i<20000;i++){const rho=(1+rnd(999))/1e6,g=1+rnd(1000),Gc=rnd(5000),l=Math.ceil(4*g/rho),j=1+rnd(50),A=x=>10*(l+Gc)*(x+1),b=Math.ceil(4*A(j)/(7*rho))+rnd(1e6)*rnd(100),b1=b-l;T(b>=l&&rho*l/4>=g*(1-1e-12)&&3*l+g+Gc+A(j-1)-7*rho*b1/4<0&&A(j-1)+3*l+2*g+Gc+rho*b1/4<=A(j)+rho*b/4,'(12.1)');const As=A(j),B=Math.ceil(100*As/rho)+1+rnd(1e6)*rnd(100),L=Math.ceil(rho*B/50);T(3*L+g+Gc+As-7*rho*(B-L)/4<=-rho*B&&L>=rho*B/50*(1-1e-12),'(12.2)')}
for(let y=0;y<1e5;y+=7)T(lg(2+y)<=4+y/8,'logarithm');
// numbers in the notes
T(near(2**.05-1,.0353,1e-2)&&near(1001**.001,1.0069,1e-4)&&near(lg(4001)/1000,.012,1e-2)&&near(lg(1002*2-2),10.97,1e-2)&&1000/256>3&&175*1>10*lg(175000)&&Math.round(Math.exp(10))===22026,'small numbers');
console.log('other-13: '+ok+' passed, '+bad+' failed');process.exit(bad?1:0);
