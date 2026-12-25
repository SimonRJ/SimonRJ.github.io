// Extra checks for the notes on every sentence of stanley-11b (Spink and Tewari). The main checks are stanley_11b.py and stanley_11b_forms.py. node stanley-11b.js
// It runs the calculating part of the page's own pictures file and compares it with separate calculations.
const fs=require('fs'),path=require('path'),assert=require('assert');let done=0;const ok=(v,m)=>{assert(v,m);done++};
const src=fs.readFileSync(path.join(__dirname,'../../../../assets/papers/stanley-11b-viz.js'),'utf8');
const nul=()=>{},window={paperScenes:new Proxy({},{get:()=>({last:0,draw:()=>'',title:''})})},W={scene:nul,steps:nul,widget:nul,lesson:nul,clip:nul,make:()=>({})};
new Function('window','W',src)(window,W);const S=window.STANLEY11B,eq=(a,b,m)=>ok(JSON.stringify(a)===JSON.stringify(b),(m||'')+JSON.stringify(a)+' / '+JSON.stringify(b));
const pw=s=>[...s].map(Number),I=w=>S.inv(pw(w)).map(p=>p.join('')).join(' ');
eq(I('1423'),'23 24');eq(I('2143'),'12 34');eq(I('213'),'12');eq(I('132'),'23');eq(S.Cc(pw('1423')),2);eq(S.Cc(pw('4321')),12);eq(S.Cc(pw('4231')),12);eq(S.Cc(pw('2431')),6);eq(S.Cc(pw('321')),2);
eq(S.show(S.schub(pw('1423'))),'x₁² + x₁x₂ + x₂²');eq(S.show(S.schub(pw('4231'))),'x₁³x₂x₃');eq(S.show(S.schub(pw('4321'))),'x₁³x₂²x₃');eq(S.show(S.schub(pw('132'))),'x₁ + x₂');
eq(S.expand(S.pmul(S.schub(pw('132')),S.schub(pw('213'))),3).map(e=>e[0].join('')+':'+e[1]).sort(),['231:1','312:1']);
// moves
eq(S.theta(1,2,{'23,24':1}),{'13,24':1,'14,23':-1});eq(S.theta(1,2,S.theta(1,2,{'23,24':1})),{'13,14':2});eq(S.theta(3,4,{'13':1}),{'14':-1});eq(S.theta(2,3,{'12':1}),{'13':-1});
// Theorem 2 against divided differences for all triples with n = 3 and n = 4, and w without moves in Example 3
const fact=n=>n<2?1:n*fact(n-1);let triples=0;
for(const n of [3,4]){const P=S.perms(n),N=n*(n-1)/2,C0=S.Cc([...Array(n)].map((_,i)=>n-i));for(const u of P)for(const v of P)for(const w of P){if(u.join()>v.join()||v.join()>w.join()||S.inv(u).length+S.inv(v).length+S.inv(w).length!==N)continue;const s=S.terms(u,v,w).reduce((a,t)=>a+t[3]*t[4]**2,0)*S.Cc(u)*S.Cc(v)*S.Cc(w)/C0;ok(Math.abs(s-S.cnum(u,v,w))<1e-9,[u,v,w]);triples++}}
{const T=S.terms(pw('1423'),pw('1423'),pw('2143'));ok(T.length===3&&T.every(t=>!t[2].length&&t[3]*t[4]**2===1));const R=S.terms(pw('213'),pw('213'),pw('132'));ok(R.length===2&&R.every(t=>!t[2].length&&Math.abs(t[4])===1&&t[3]===1&&t[0].length+t[1].length===1))}
// Fact 6 for every set of pairs with n = 4 and every move; defects after moves; the defect formula of Lemma 4
const A=['12','13','14','23','24','34'],same=(a,b)=>!Object.keys(S.addz(a,Object.fromEntries(Object.entries(b).map(([k,v])=>[k,-v])))).length;
for(let m=0;m<64;m++){const L=A.filter((_,i)=>m>>i&1),z={[L.join()]:1};ok(!Object.keys(S.merge(S.merge(z))).length);for(const p of A)ok(same(S.theta(+p[0],+p[1],z),S.addz(S.times(p,S.merge(z)),S.merge(S.times(p,z)))),L+' '+p);
 const eta=T=>[1,2,3,4].map(k=>T.reduce((s,p)=>s+(+p[0]===k)-(+p[1]===k),0)),a=eta(L),b=eta(A.filter(p=>!L.includes(p)));ok(a.reduce((s,x,i)=>s+x*b[i],0)/2===S.defect(L,4));eq(a.map((x,i)=>x+b[i]),[3,1,-1,-3])}
for(const n of [3,4])for(const w of S.perms(n)){ok(!Object.keys(S.merge({[S.inv(w).map(p=>p.join('')).join()]:1})).length||!S.inv(w).length);for(const [g,z] of S.routes(w))if(g.length)for(const k in z)ok(S.defect(k.split(','),n)>0)}
// exponents, reversed pairs, signs, lengths, factorials
const n=4,run=e=>{let f=new Map([[e.join(),1]]);for(const i of S.down([1,2,3,4]))f=S.ddf(f,i);return f.get('0,0,0,0')||0};ok(run([3,2,1,0])===1&&run([2,3,1,0])===-1&&run([3,3,0,0])===0&&run([0,1,2,3])===1);
for(let N=2;N<8;N++)for(let a=1;a<N;a++)for(let b=a+1;b<=N;b++){const m=k=>k===a?b:k===b?a:k;let c=0;for(let i=1;i<=N;i++)for(let j=i+1;j<=N;j++)if(m(i)>m(j))c++;ok(c===1+2*(b-a-1))}
for(let p=0;p<9;p++)for(let q=0;q<9;q++)ok(((p+q)**2)%4===(p*p+q*q+2*(p*q%2))%4);
for(let N=2;N<7;N++){let c=1,l=0;for(let i=1;i<=N;i++)for(let j=i+1;j<=N;j++){c*=j-i;l+=j-i}let f=1;for(let i=1;i<N;i++)f*=fact(i);ok(c===f&&l===(N+1)*N*(N-1)/6)}
// the chain between I(ws_i) and I(w) has g members
for(const w of S.perms(5))for(let i=1;i<5;i++)if(w[i-1]>w[i]){const g=w[i-1]-w[i];ok(w.filter((v,k)=>v<w[i-1]&&v>w[i]).length===g-1);const y=w.slice();[y[i-1],y[i]]=[y[i],y[i-1]];ok(S.Cc(w)===g*S.Cc(y));let z={[S.inv(y).map(p=>p.join('')).join()]:1};for(let t=1;t<g;t++)z=S.theta(i,i+1,z);const T=S.inv(w).map(p=>p.join('')).filter(p=>p!==''+i+(i+1)).join();if(T)ok(Object.keys(z).join()===T&&Math.abs(z[T])===fact(g-1),[w,i]);ok(!Object.keys(S.theta(i,i+1,z)).length)}
console.log('all:',done,'- triples compared:',triples);
