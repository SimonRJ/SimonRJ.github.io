// node research/tools/originals/checks/opac_001_tools.js : tests the functions behind the pictures of Sections 18 to 21 and the appendices.
const D='../../../../assets/papers/opac-001-',t=require(D+'tools.js'),X=require(D+'walks.js'),M=require(D+'maps.js'),R=require(D+'ranks.js'),bad=[];let n=0;const ok=(c,w)=>{n++;if(!c&&bad.length<12)bad.push(w)},span=k=>[...Array(k).keys()],J=JSON.stringify;
const words=L=>span(2**L).map(v=>v.toString(2).padStart(L,'0'));let seed=5;const rnd=()=>(seed=(seed*1103515245+12345)%2147483648)/2147483648;
for(let c=0;c<300;c++){const L=1+Math.floor(rnd()*5),W=words(L).filter(()=>rnd()<.6);W.forEach((w,i)=>{ok(t.encode(W,w).k===i,'encode');ok(t.decode(W,L,i).w===w,'decode')});const V=words(L+1).sort(()=>rnd()-.5).slice(0,W.length).sort();if(V.length===W.length&&W.length){const F=t.rounding(W,V),G=t.rounding(V,W);W.forEach(w=>ok(V.reduce((s,v)=>s+F(w,v),0)===1,'row'));V.forEach(v=>ok(W.reduce((s,w)=>s+F(w,v),0)===1,'col'));W.forEach(w=>V.forEach(v=>ok(F(w,v)===G(v,w),'swap')))}}
for(let L=0;L<6;L++)for(let N=0;N<=2**L;N++)for(let a=0;a<=L;a++)for(let v=0;v<2**a;v++)ok(t.padded(N,L,v,a)===words(L).filter((w,i)=>i<N&&w.startsWith(a?v.toString(2).padStart(a,'0'):'')).length,'pad');
const three={next:[[0,1],[2,0],[1,2]],final:[1,0,0]},runs={next:[[0,1],[0,2],[2,2]],final:[1,1,0]};for(let L=0;L<9;L++){const w=L?words(L):[''];ok(t.rowsOf(three,L)[L][0]===w.filter(x=>parseInt(x||'0',2)%3===0).length,'three');ok(t.rowsOf(runs,L)[L][0]===w.filter(x=>!x.includes('11')).length,'runs')}
for(let k=1;k<=14;k++)X.partitions(k).forEach(l=>{const f=t.frob(l);ok(f.reduce((s,[a,b])=>s+a+b+1,0)===k&&f[0][0]-f[0][1]===X.rank(l)&&J(t.frob(M.conj(l)))===J(f.map(([a,b])=>[b,a]))&&f.every(([a,b],i)=>!i||a<f[i-1][0]&&b<f[i-1][1]),'frob')});
for(let m=1;m<=16;m++)for(let s=0;s<=50;s++)ok(t.triples(m+1,s)===t.triples(m,s-3)+t.added(m,s),'triples');
for(const k of [1,2])for(let e=0;e<=24;e++){const s=o=>J(Object.entries(o).sort());ok(s(t.mixedLeft(k,e))===s(t.mixedRight(k,e)),['C',k,e])}
for(let i=-6;i<=7;i++){const {L,R}=t.quint(i,60);ok(J(L)===J(R),['D4',i])}
for(let i=-4;i<=4;i++){const a=t.quint(i,40).L,b=t.quint(i+4,40).L,s=i+1;for(let e=0;e<=40;e++){const f=e-s;if(f>=0&&f<=40)ok(b[e]===a[f],['ladder',i,e]);else if(f<0)ok(b[e]===0,['ladder',i,e])}}
for(const [p,q] of [[5,4],[7,5]])for(let m=q;m<=26;m+=p)ok(new Set(t.classes(p,m)).size===1,'classes');
for(const p of [5,7]){for(let L=1;L<=60;L++)ok(t.leftOver(p,L).length===t.rest(p,L),['left',p,L])}
for(const p of [5,7,9,11,13]){const h=(p-1)/2,O=t.twoOrbits(p),w=O.map(o=>o.map(([a,b])=>a+b));ok(O.length===h&&O.every(o=>o.length===p),'orbits');const big=w.filter(o=>o.includes(p-2));ok(big.length===1&&big[0].includes(2-p),'both ends')}
ok(t.inCut(2,1,2,7,5)&&!t.inCut(2,1,2,3,2),'cut');for(let y=1;y<40;y++)for(let x=0;x<80;x++)ok(t.inCut(2,1,2,x,y)===(x/y<Math.SQRT2),'root');
{let N=2;const cost=N=>18*N**11;while(Number(R.P(N))<=cost(N))N++;ok(N===1240,['cross',N])}
// Lemma 13.2: the stored partition has the right size and shape, and the hooks can be read back.
{const seen=new Set();for(const N of [16000,16001,16004,20009])for(let l=1;l<=60;l++)for(let s=1;s<=40;s++){const h=t.hooks(l,N,s*7919+l);if(!h)continue;for(const T0 of [Math.ceil(N/2)-12,Math.ceil(N/2)]){const o=t.store(h,T0),w=[N,l,s,T0];ok(!!o,['room',w]);if(!o)continue;const k=Object.keys(o.P).map(Number),top=Math.max(...k);
 ok(h.reduce((a,b)=>a+b)===N&&h.every((x,i)=>x%2===1&&x>0&&(!i||x<h[i-1])),['hooks',w]);ok(k.reduce((a,v)=>a+v*o.P[v],0)===T0,['size',w]);ok(Math.min(...k)>1&&o.P[top]>1&&top===o.top&&top>=28,['shape',w]);ok(J(t.unstore(o.P,N))===J(h),['back',w]);
 const id=N+'/'+T0+'/'+J(Object.entries(o.P));const hh=J(h);seen[id]??=hh;ok(seen[id]===hh,['different',w])}}}
console.log(n+' checks',bad.length?bad:'all right');process.exit(bad.length?1:0);
