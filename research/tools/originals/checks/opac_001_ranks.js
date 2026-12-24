// node research/tools/originals/checks/opac_001_ranks.js : tests Sections 13 to 17 (ranks, cranks, their mirrors, five-core crank) as the paper states them.
const D='../../../../assets/papers/opac-001-',R=require(D+'ranks.js'),X=require(D+'walks.js'),Z=require(D+'cycles.js'),M=require(D+'maps.js'),{mod,rank}=X,{key,conj}=M,bad=[];let n=0;const ok=(c,w)=>{n++;if(!c&&bad.length<12)bad.push(w)},say=(w,v)=>process.argv[2]&&console.log(w,v);
const flipself=l=>key(conj(l))===key(l),LIM=33;
const self=R.selfs(3000);
for(let N=2;N<=26;N++){const L=X.partitions(N);const a=R.count(L,R.modrank),c=R.count(L,R.crank);for(let m=0;m<=N;m++){if(N>2)ok(Number(R.modrankCount(N,m))===(a[m]||0),['rank formula',N,m]);ok(Number(R.crankCount(N,m))===(c[m]||0),['crank formula',N,m])}ok(L.filter(flipself).length===Number(self[N]),'self');
 // the mirror of the crank
 let fix=0;L.forEach(l=>{const q=R.pseudo(l);ok(key(R.pseudo(q))===key(l)&&q.reduce((x,y)=>x+y,0)===N&&R.crank(q)===-R.crank(l),['pseudo',l,q]);if(key(q)===key(l))fix++});ok(fix===Number(self[N]),['pseudo fixed',N,fix])}
// Theorem 13.1
const eq=[];const tab=[];for(const [p,r] of [[5,4],[7,5]])for(let N=r;N<=2500;N+=p){const c=R.rankCentre(p,N),d=c-self[N];ok(d>=0n&&d%2n===0n,['13.1',p,N]);if(d===0n)eq.push(p+'/'+N);if(N<39)tab.push([p,N,Number(self[N]),Number(c)]);if(N>=39){const h=(p-1)/2;ok(R.modrankCount(N,h)-R.modrankCount(N,h+1)>=self[N]+2n,['first drop',p,N])}}
ok(eq.join()==='5/4,5/9,5/14,7/5,7/12,7/19',eq);say('N, s, c',tab.join(' | '));
// Theorem 13.1 and 14.1 with the general program of Theorem 10.1
for(const [p,r] of [[5,4],[7,5]])for(let N=r;N<=LIM;N+=p){const k=(N-r)/p,L=X.partitions(N),s=L.filter(flipself).length,Mr=Z.plan(R.count(L,R.modrank),s,p),O=Z.plan(R.count(L,rank),s,p),e=k===0?1:[9,14].includes(N)&&p===5||[12,19].includes(N)&&p===7?3:2;ok(Mr.ok&&Mr.D===0,['modified',p,N]);ok(O.ok&&O.D===e&&O.W===p+1&&O.V===2*(p-1)*(L.length/p+e),['14.1',p,N,O.D])}
// larger sizes through the counting formulas
for(const [p,r] of [[5,4],[7,5]])for(let N=39+mod(r-39,p);N<=100;N+=p){const P={};for(let m=0;m<=N;m++)P[m]=P[-m]=Number(R.modrankCount(N,m));P[N-2]--;P[2-N]--;P[N-1]=(P[N-1]||0)+1;P[1-N]=(P[1-N]||0)+1;const O=Z.plan(P,Number(self[N]),p);ok(O&&O.ok&&O.D===2,['14.1 large',p,N,O&&O.D])}
// Lemma 13.2 : where it starts to hold
{let last=0;for(let N=2;N<=2500;N++){const t=Math.ceil(N/2-12);if(t<2)continue;if(!(R.P(t)-2n*R.P(t-1)+R.P(t-2)>self[N]))last=N}say('Lemma 13.2 holds from size',last+1);ok(last<16000,'lemma')}
// the nine example
{const T='72 81 9 621 711,51111 5211 531 32211 42111,4311 432 522 54 63,4221 222111 22221 33111 3321,333 441 6111 411111 3222,2211111 3111111 321111 111111111 21111111'.split(',').map(r=>r.split(' ').map(s=>[...s].map(Number)));ok(new Set(T.flat().map(key)).size===30,'nine all');const F=new Map();T.forEach(r=>{const v=r.map(R.modrank);ok(Math.max(...v)-Math.min(...v)===4,['nine interval',v]);r.forEach((l,i)=>{ok(mod(R.modrank(l)-i,5)===0,'nine hour');F.set(key(l),r[(i+1)%5])})});T.flat().forEach(l=>ok(key(conj(F.get(key(conj(F.get(key(l)))))))===key(l),['nine mirror',l]));
 const st=T.map(r=>Math.min(...r.map(R.modrank))).sort((a,b)=>a-b).join();ok(st==='-7,-4,-2,-2,0,3',['starts',st]);let out=0;const S0=l=>l.length===1?Array(l[0]).fill(1):l[0]===1?[l.length]:l;T.forEach(r=>[0,1].forEach(q=>{let hit=false;for(let i=0;i<5;i++)if(key(S0(X.wire(5,9,q,S0(r[q]),i)[0]))===key(r[q+1]))hit=true;if(!hit)out++}));ok(out===1,['support',out]);
 const x=[3,1,1,1,1,1,1],S=l=>l.length===1?Array(l[0]).fill(1):l[0]===1?[l.length]:l,o=[];for(let i=0;i<5;i++)o.push(R.modrank(S(X.wire(5,9,1,S(x),i)[0])));ok(o.join()==='2,7,7,2,7',['nine',o])}
// Theorem 15.1
const def=[];for(const [p,r,b] of [[5,4,1],[7,5,1],[11,6,1],[5,4,2]]){const lo=[],e=[];for(let N=r;N<=1500;N+=p){const d=R.crankCentre(p,b,N)-self[N];ok(d%2n===0n,'parity');if(d<0n)lo.push(N+(d===-2n?'':'!'));if(d===0n)e.push(N)}def.push([p,b,lo.join('+'),e.join('+')].join(':'))}
ok(def.join()==='5:1:9:4+14+19,7:1:12:5+19,11:1:17:6,5:2:9:4+14',def);
// Theorem 15.3
for(const [p,r] of [[5,4],[7,5],[11,6]])for(let N=r+p;N<=LIM;N+=p){const L=X.partitions(N),s=Number(self[N]),O=Z.plan(R.count(L,R.crank),s,p),e=2+(N===r+p?1:0),Q=Z.plan(R.count(L,R.modcrank(p)),s,p);ok(O.ok&&O.D===e&&O.V===2*(p-1)*(L.length/p+e),['15.3',p,N,O.D]);ok(Q.ok&&Q.D===(N===r+p?1:0),['15.2',p,N,Q.D])}
for(const [p,N,w] of [[5,4,'0,-4,2,-2,4;8;6;24'],[7,5,'0,1,-5,3,-3,5,-1;10;8;36'],[11,6,'0,1,2,3,4,-6,6,-4,-3,-2,-1;12;12;40']]){const v=X.partitions(N).map(R.crank).sort((a,b)=>mod(a,p)-mod(b,p)),J=v.map((x,i)=>Math.abs(v[(i+1)%p]-x));ok([v.join(),Math.max(...v)-Math.min(...v),Math.max(...J),J.reduce((a,b)=>a+b)].join(';')===w,['k=0',p,v])}
// Section 17
{const rows={};for(const N of [4,9,14,19,24,29,34]){X.partitions(N).filter(l=>M.durfee&&R.iscore(l,10)).forEach(l=>{const k=R.kappa(l);ok(k,['kappa',l]);const id=N+'/'+R.bg(l);(rows[id]??={})[k.k]=((rows[id]??={})[k.k]||0)+1})}const neg=[];for(const id in rows){const P=rows[id],lo=Math.min(...Object.keys(P).map(Number)),hi=Math.max(...Object.keys(P).map(Number)),c={};for(let i=lo;i<=hi+5;i++){c[i]=(c[i-5]||0)+(P[i]||0)-(P[i-1]||0);if(i>hi-4)ok(c[i]===0,['tail',id,i]);if(c[i]<0)neg.push(id+'/'+i+'/'+c[i])}if(id==='34/0')ok([-6,-5,-4,-3,-2,-1,0,1,2,3,4,5,6].map(i=>c[i]||0).join()==='4,4,1,20,7,18,-4,18,7,20,1,4,4',['row 34',c]);if(id==='24/0')ok(c[0]===8,['24',c[0]])}ok(neg.join()==='34/0/0/-4',neg);
 // removing a rim hook of ten keeps both numbers: all partitions of 14
 const hooks=l=>{const k=l.length,b=l.map((x,i)=>x+k-1-i),o=[];b.forEach(x=>{if(x>=10&&!b.includes(x-10))o.push(b.map(y=>y===x?x-10:y).sort((p,q)=>q-p).map((y,i)=>y-(k-1-i)).filter(y=>y))});return o};X.partitions(24).forEach(l=>hooks(l).forEach(q=>ok(R.bg(q)===R.bg(l)&&R.kappa(q).k===R.kappa(l).k,['hook',l,q])))}
console.log(n+' checks',bad.length?bad:'all right');process.exit(bad.length?1:0);
