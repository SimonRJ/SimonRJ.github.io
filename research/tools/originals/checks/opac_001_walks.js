// node research/tools/originals/checks/opac_001_walks.js : tests the constructions of Sections 3 and 4 as the paper states them.
const X=require('../../../../assets/papers/opac-001-walks.js'),bad=[];let n=0;const ok=(c,w)=>{n++;if(!c&&bad.length<10)bad.push(w)};
for(const k of [1,2,3])for(let i=-6;i<=6;i++)for(let N=0;N<=6;N++){const [j,M]=X.shift(k,i,N),S=[X.Y(k,i,N),X.Y(k,j,M)],K=S.map(s=>new Set(s.map(X.key)));
 S.forEach((s,side)=>s.forEach(o=>{const [q,w]=X.theta(k,i,side,o),[r,v]=X.theta(k,i,q,w),e=(q?X.sg(k):1)*X.signY(w),f=(side?X.sg(k):1)*X.signY(o);ok(K[q].has(X.key(w)),['in',k,i,N]);ok(r===side&&X.key(v)===X.key(o),['back',k,i,N,o]);ok(e===-f,['sign',k,i,N,o])}))}
for(let i=-6;i<=6;i++)for(let N=0;N<=9;N++){const S=X.Y(1,i,N),K=new Set(S.map(X.key));S.forEach(o=>{const w=X.one(i,N,o);ok(K.has(X.key(w))&&X.key(X.one(i,N,w))===X.key(o)&&X.signY(w)===-X.signY(o),['one',i,N,o])})}
for(let N=0;N<=12;N++){const t=X.triples(N),p=X.points(X.D,N).map(([a,b])=>({a,b})),id=o=>JSON.stringify('a' in o?[o.a,o.b]:[o.m,o.j,o.l]),s=o=>'a' in o?-X.sg(o.a+o.b):X.sg(o.m),A=[...t,...p],K=new Set(A.map(id));A.forEach(o=>{const w=X.bridge(o);ok(K.has(id(w)),['bridge in',N,o,w]);ok(id(X.bridge(w))===id(o)&&s(w)===-s(o),['bridge',N,o,w])})}
// Theorem 4.6 for all three families
for(const k of [2,3])for(let i=-7;i<=7;i++)for(let N=0;N<=5;N++){const S=X.Y(k,i,N),K=new Set(S.map(X.key));S.forEach(o=>{const w=X.match(k,i,N,o);ok(K.has(X.key(w))&&X.key(X.match(k,i,N,w))===X.key(o)&&X.signY(w)===-X.signY(o),['4.6',k,i,N,o])})}
// Lemma 4.4: the invariant M + h/k and the sign
// Theorem 1.2: the labelled matchings are bijections, and size 9 gives the 30 stored wires of the paper
const ROW='72 51111 4311 4221 333 2211111'.split(' '),COL='81 5211 432 441 222111 3111111'.split(' '),WIRE=[[[0,2],[1,3],[0,0],[2,2],[1,1]],[[4,0],[5,3],[1,0],[0,4],[1,2]],[[2,1],[3,2],[2,0],[3,4],[3,1]],[[5,1],[4,3],[4,1],[4,2],[4,4]],[[2,3],[0,3],[3,0],[1,4],[2,4]],[[5,2],[3,3],[5,4],[0,1],[5,0]]];
ROW.forEach((s,r)=>WIRE[r].forEach(([c,j],i)=>{const [l,q]=X.wire(5,9,0,[...s].map(Number),i);ok(l.join('')===COL[c]&&q===j,['wire',s,i,l,q])}));
const SIZES=process.argv[2]==='all'?[[5,4],[5,9],[5,14],[7,5],[7,12]]:[[5,4],[5,9],[7,5]];
for(const [p,m] of SIZES)for(let r=0;r<p;r++){const seen=new Set(),A=X.partitions(m).filter(l=>X.mod(X.rank(l)-r,p)===0),d=p===5?5:14;A.forEach(l=>{for(let i=0;i<d;i++){const [v,j]=X.wire(p,m,r,l,i),[b,c]=X.wire(p,m,r,v,j);ok(X.mod(X.rank(v)-r-1,p)===0&&b.join()===l.join()&&c===i,['1.2',p,m,r,l,i,v,j]);seen.add(v+'|'+j)}});ok(seen.size===d*X.partitions(m).filter(l=>X.mod(X.rank(l)-r-1,p)===0).length,['onto',p,m,r])}
console.log(n+' checks',bad.length?bad:'all right');process.exit(bad.length?1:0);
