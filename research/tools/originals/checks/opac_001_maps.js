// node research/tools/originals/checks/opac_001_maps.js : tests Sections 6 to 8 (ports, boundary rule, strips) as the paper states them.
const M=require('../../../../assets/papers/opac-001-maps.js'),X=require('../../../../assets/papers/opac-001-walks.js'),{mod,rank}=X,{key,conj}=M,bad=[];let n=0;const ok=(c,w)=>{n++;if(!c&&bad.length<12)bad.push(w)};
const P=s=>[...s].map(Number),laws=(p,N,g,w)=>X.partitions(N).forEach(l=>{const y=g(l);ok(y.reduce((a,b)=>a+b,0)===N&&mod(rank(y)-rank(l)-1,p)===0,[w,'rank',p,N,l,y]);let z=l;const seen=new Set();for(let i=0;i<p;i++){seen.add(key(z));z=g(z)}ok(key(z)===key(l)&&seen.size===p,[w,'period',p,N,l]);ok(key(conj(g(conj(y))))===key(l),[w,'mirror',p,N,l])});
// Section 6
for(const [p,N] of [[5,4],[5,9],[7,5]])laws(p,N,M.f(p,N),'f');
{const s=M.seedMaps(5,9)[0],row='72 51111 4311 4221 333 2211111'.split(' '),col='81 5211 432 441 222111 3111111'.split(' ');
 ok(row.map(r=>'abcdef'[col.indexOf(s.to.get(key(P(r))).join(''))]).join('')==='aecfdb','g0');ok(s.rounds.length===2&&s.rounds[0].acc.size===4&&s.rounds[1].acc.size===2,['rounds',s.rounds.map(r=>r.acc.size)]);
 const tab=row.map(r=>col.map(c=>[0,1,2,3,4].filter(i=>X.wire(5,9,0,P(r),i)[0].join('')===c).length));ok(tab.join(' ')==='2,2,1,0,0,0 1,2,0,0,1,1 0,0,2,3,0,0 0,0,0,0,4,1 1,1,2,1,0,0 1,0,0,1,0,3',tab.join(' '));
 let c=0;const go=(i,u)=>{if(i===6){c++;return}for(let j=0;j<6;j++)if(tab[i][j]&&!u.includes(j))go(i+1,[...u,j])};go(0,[]);ok(c===16,['supports',c]);
 let l=[7,2],o=[];const f=M.f(5,9);for(let i=0;i<5;i++){o.push(l.join(''));l=f(l)}ok(o.join()==='72,81,6111,32211,42111',o);
 l=[3,1,1];o=[];const f5=M.f(7,5);for(let i=0;i<7;i++){o.push(l.join(''));l=f5(l)}ok(o.join()==='311,32,41,11111,5,2111,221',o)}
for(const [p,N] of [[5,9],[7,5]]){const f=M.f(p,N),s=X.partitions(N).filter(l=>key(l)===key(conj(l))).length;for(let t=0;t<p;t++){const fix=X.partitions(N).filter(l=>{let z=conj(l);for(let i=0;i<t;i++)z=f(z);return key(z)===key(l)}).length;ok(fix===s,['axes',p,N,t,fix,s])}}
// Lemma 6.1 and Prop 6.2 on random wires
{let q=7;const R=m=>(q=(q*1103515245+12345)%2147483648)%m;for(let t=0;t<300;t++){const d=1+R(6),m=1+R(12),S=[...Array(d*m).keys()];for(let i=S.length-1;i>0;i--){const j=R(i+1);[S[i],S[j]]=[S[j],S[i]]}const W=M.reduce(Array(m).fill(0),Array(m).fill(0),d,(v,i)=>[Math.floor(S[v*d+i]/d),S[v*d+i]%d]);ok(new Set(W.g).size===m&&!W.g.includes(undefined),'port bijection');let a=m;W.rounds.forEach(r=>{ok(a<=d*r.acc.size,'1/d');a-=r.acc.size})}
 const W=M.reduce([0,0,0,0,0],[0,0,0,0,0],5,(x,i)=>[i,x]);ok(W.rounds[0].acc.size===1,'sharp')}
// Section 7
for(const [p,N] of [[5,4],[5,9],[5,14],[7,5],[7,12]]){laws(p,N,M.boundary(p,N),'g');for(let r=0;r<p;r++)for(let t=0;t<p;t++)M.cls(p,N,r).forEach(l=>ok(key(M.transfer(p,N,t,r,M.transfer(p,N,r,t,l)))===key(l),['T',p,N,r,t]))}
for(const [p,N,l0,w] of [[5,9,[7,2],'5,-4,-8,-2,-6'],[7,12,[4,4,4],'1,-5,-4,4,5,-1,0']]){let l=l0,o=[];const g=M.boundary(p,N);for(let i=0;i<p;i++){o.push(rank(l));l=g(l)}ok(o.join()===w,['orbit',o])}
ok(M.word(9,[7,2])==='00'+'1'+'00000'+'1'+'0'.repeat(10),'word');{const C=M.counts(5,9);ok([0,1,2,3,4,5,6,7].map(k=>C(1,'0'.repeat(k))).join()==='6,6,5,5,5,4,2,1','B row');ok(C(0,'00')===6&&C(0,'001')===1,'A')}ok(key(M.transfer(5,9,0,1,[7,2]))==='2,2,2,1,1,1','T01');
for(const [p,N] of [[5,9],[5,14],[7,12]]){const g=M.boundary(p,N),A=M.cls(p,N,0).sort((a,b)=>{for(let i=0;;i++)if(a[i]!==b[i])return (a[i]||0)-(b[i]||0)}),v=A.map(g),lt=(a,b)=>{for(let i=0;;i++)if(a[i]!==b[i])return (a[i]||0)<(b[i]||0)};ok(v.some((x,i)=>i&&lt(x,v[i-1])),['inversion',p,N])}
// Section 8
const U={};for(const [p,N] of [[5,4],[5,9],[5,14],[5,19],[5,24],[7,5],[7,12],[7,19],[7,26]]){const h=(p-1)/2;let c=0;X.partitions(N).forEach(l=>{ok(key(M.unab(M.ab(l)))===key(l),'ab');const s=M.strip(p,l),t=M.strip(p,conj(l));ok(!s===!t,'stable');if(!s)return;c++;ok(mod(rank(s.to)-rank(l)-1,p)===0,'S rank');ok(key(M.strip(p,s.to,-1).to)===key(l),'S inverse');let z=l,k=0;do{z=M.strip(p,z).to;k++}while(key(z)!==key(l));ok(k===p,'S period');ok(key(conj(M.strip(p,conj(s.to)).to))===key(l),'S mirror');const d=M.cells(l,s.to);ok(d===h*s.i||d===(h+1)*s.i,['cells',p,N,l,s,d])});U[p+'/'+N]=c+' of '+X.partitions(N).length}
for(const [p,N] of [[5,4],[5,9],[7,5]])laws(p,N,M.mixed(p,N),'T');
{const s=M.strip(5,[5,1,1,1,1]);ok(key(s.to)==='3,1,1,1,1,1,1'&&s.j===2,'hook')}
console.log(n+' checks',bad.length?bad:'all right');if(process.argv[2])console.log(U);process.exit(bad.length?1:0);
