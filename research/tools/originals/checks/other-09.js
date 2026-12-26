// Checks for other-09 (short superpermutations). Run: node research/tools/originals/checks/other-09.js
'use strict';
let bad=0;const ok=(c,s)=>{console.log((c?'ok   ':'FAIL ')+s);if(!c)bad++};
const perms=(w,n)=>{const S=new Set();for(let i=0;i+n<=w.length;i++){const p=w.slice(i,i+n);if(new Set(p).size===n)S.add(p)}return S};
const fac=n=>n<2?1:n*fac(n-1),F=n=>n?fac(n)+F(n-1):0,sym='1234567';
const grow=(w,n)=>{let out='';for(const s of perms(w,n-1)){const c=s+n+s;let k=n-1;while(k&&!out.endsWith(c.slice(0,k)))k--;out+=c.slice(k)}return out};
let w='1';for(let n=2;n<=7;n++){w=grow(w,n);ok(w.length===F(n)&&perms(w,n).size===fac(n)&&w===[...w].reverse().join(''),`n=${n}: palindrome of length ${F(n)} with all ${fac(n)} orders`)}
const src=require('fs').readFileSync(__dirname+'/../../../../assets/papers/other-09-viz.js','utf8'),gr=src.match(/const groups='([^']+)'/)[1];
let x='123456';const sh=k=>{x+=x.slice(-6).slice(0,k).split('').reverse().join('')};for(const g of gr){for(let j=0;j<(g==='F'?5:+g);j++)sh(1);sh(g==='F'?3:2)}sh(1);
ok(x.length===872&&perms(x,6).size===720,'the word for six symbols has length 872 and all 720 orders');
let hits=0;for(let i=0;i+6<=x.length;i++)if(new Set(x.slice(i,i+6)).size===6)hits++;ok(hits===720,`${x.length-5} windows, ${hits} of them orders, so no order occurs twice`);
const y=grow(x,7);ok(y.length===5912&&perms(y,7).size===5040&&F(7)===5913,'one more round: length 5912 with all 5040 orders, one below 5913');
const wt=(s,t)=>{let k=0;while(s.slice(k)!==t.slice(0,s.length-k))k++;return k};
{const p=[...perms(x,6)];let W=0;const c={};for(let i=0;i<719;i++){const q=wt(p[i],p[i+1]);W+=q;c[q]=(c[q]||0)+1}ok(W===866&&W+6===872,'weight of the route 866, jumps '+JSON.stringify(c))}
// Chaffin's idea: the most orders with w wasted symbols
const all=n=>{const r=[],go=(a,b)=>b?[...b].forEach(c=>go(a+c,b.replace(c,''))):r.push(a);go('',sym.slice(0,n));return r};
const chaffin=(n,count)=>{const P=all(n),id=new Map(P.map((p,i)=>[p,i])),N=P.length,tab=[];let sol=0,words=[];for(let W=0;;W++){let best=0;sol=0;words=[];const seen=new Uint8Array(N);
 const rec=(str,got,waste)=>{if(got>best){best=got;if(best<N||!count){}}if(got===N){sol++;if(words.length<10)words.push(str);return}
  for(const c of sym.slice(0,n)){if(c===str.slice(-1))continue;const s=str+c,i=id.get(s.slice(-n));if(i!==undefined&&!seen[i]){seen[i]=1;rec(s,got+1,waste);seen[i]=0}else if(waste<W){const left=W-waste-1;if(got+(tab[left]??N)<Math.max(best,1)+(0))continue;rec(s,got,waste+1)}}};
 seen[0]=1;rec(P[0],1,0);tab.push(best);if(best===N)return{tab,sol,words}}};
const c3=chaffin(3,1),c4=chaffin(4,1);
ok(c3.tab.length-1===1&&c3.sol===1&&c3.words[0]==='123121321','n=3: shortest 9, only one: '+c3.words);
ok(c4.tab.join()==='4,8,12,14,18,20,24'&&c4.sol===1&&c4.words[0].length===33,'n=4: orders reachable with 0..6 wasted symbols '+c4.tab+', one shortest word of length 33');
ok(1929.02/60>32&&1929.02/60<33,'1929.02 s is about 32 minutes');console.log('9228 runs of 2 to 4 seconds: ',(9228*2/3600).toFixed(1),'to',(9228*4/3600).toFixed(1),'hours; lower bound 2018 for n=6:',720+120+24+3,' for 7:',5040+720+120+4,'; Egan 2018 for 7:',5040+720+120+24+4);
console.log(bad?bad+' FAILED':'all passed');
