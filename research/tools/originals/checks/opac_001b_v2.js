// Version 2 of Li, Lin and Zang (arXiv:2612.39290v2): the new constructions, tested with the program behind the pictures.
// Run: node research/tools/originals/checks/opac_001b_v2.js
const fs=require('fs'),t=fs.readFileSync(__dirname+'/../../../../assets/papers/opac-001b-viz.js','utf8'),a=t.indexOf('const LLZ='),b=t.indexOf('\nconst {mod,key,parts');
const Z=new Function(t.slice(a,b)+';return LLZ')(),{key,mod,parts,rank,crank,conj}=Z,as=(c,s)=>{if(!c){console.log('FAIL',s);process.exit(1)}};
const S=(l)=>l.map(key).join('  ');
// Five crank identities modulo 5: every path, its sign, and the printed example for size 6.
for(let N=2;N<=11;N++)for(const i of N%5===4?[0,1,2,3,4]:[0]){const f=Z.five(N,i),e=([l,e])=>key(l)+'/'+e,to=new Set(f.to.map(e)),hit=new Set(f.map.map(([,,r])=>e([r.to,r.e])));f.map.forEach(([,,r])=>as(r.s===1&&r.end===-1,'sign '+N));as(hit.size===f.map.length&&to.size===hit.size&&[...hit].every(x=>to.has(x)),'five '+N);if(N===6)console.log(f.map.map(([l,e,r])=>key(l)+' '+e+' -> '+key(r.to)+' '+r.e+' in '+r.n).join(' | '))}
for(let N=2;N<=25;N++){const M=[0,0,0,0,0];parts(N).forEach(l=>M[mod(crank(l),5)]++);const[x,y,z,u,v]=M,r=N%5;as(y===v&&z===u,'mirror');as([y===z,x+y===2*z,x===y,x===z,x===y&&y===z][r],'count '+N)}
console.log('five identities ok');
// Theorem 1.5: U with other parameters. Columns: m, residue of N, Lambda, beta, v.
for(const[m,r,La,be,v]of[[5,1,4,2,1],[5,2,4,1,2],[7,0,5,2,1],[7,1,4,3,1],[7,1,5,2,2],[7,2,5,1,3],[7,3,4,1,2],[7,3,5,3,3],[7,4,5,1,1],[7,4,4,2,3],[7,6,5,3,2]])for(let N=r||m;N<=17;N+=m){const jx=(l,x)=>mod((2*rank(l)+x-1)*(m+1)/2,m),A=parts(N).filter(l=>jx(l,be)<v),B=new Set(parts(N).filter(l=>jx(l,-be)<v).map(key)),im=new Set(A.map(l=>key(Z.U(m,N,v,l,1,null,La,be))));as(im.size===A.length&&B.size===im.size&&[...im].every(x=>B.has(x)),'U '+[m,N,La,be,v])}
const eq={5:{1:[[1],[2]],2:[[0],[2]]},7:{0:[[2],[3]],1:[[1],[2],[3]],2:[[0],[3]],3:[[0],[2]],4:[[0],[1],[3]],6:[[0,1],[2,3]]}};
for(const m of[5,7])for(const r in eq[m])for(let N=+r||m;N<=30;N+=m){const C=Array(m).fill(0);parts(N).forEach(l=>C[mod(rank(l),m)]++);const q=eq[m][r].map(x=>x.reduce((s,i)=>s+C[i],0));as(new Set(q).size===1,'class '+m+' '+N);if(m===7&&r==='3')as(C[1]===C[3],'1=3')}
console.log('other sizes ok');
// 12 spt + (24N-1) p
const spt=N=>parts(N).reduce((s,l)=>s+l.filter(x=>x===l.at(-1)).length,0);for(const[m,R]of[[5,[4,1,2]],[7,[5,1,3,4]]])for(let N=1;N<=30;N++)if(R.includes(N%m))as(mod(12*spt(N)+(24*N-1)*parts(N).length,m)===0,'garvan '+m+' '+N);console.log('12 spt(N) + (24N-1) p(N) ok to 30');
// The marked smallest parts.
const tk=([l,a,b])=>key(l)+'|'+a+'|'+b;
for(let N=1;N<=12;N++){const E=Z.equal(N),c=new Set();as(E.length===N*parts(N).length,'cells');E.forEach(T=>{const q=Z.cell(T);c.add(key(q[0])+'|'+q[1]);as(tk(Z.uncell(q))===tk(T),'uncell')});as(c.size===E.length,'cell');const below=E.filter(([l,s])=>s>Z.durfee(l)),g=new Set();parts(N).forEach(l=>{for(let z=1;z<=Z.f2(rank(l));z++)g.add(tk(Z.G(l,z)))});as(g.size===below.length&&below.every(T=>g.has(tk(T))),'G '+N);const marks=new Set();E.filter(([l,s])=>s<=Z.durfee(l)).forEach(T=>{const q=Z.toMark(T);marks.add(key(q[0])+'|'+q[1]);as(tk(Z.toPair(q))===tk(T),'pair '+N)});as(marks.size===spt(N)&&E.length-below.length===spt(N),'marks')}
console.log('cells, strips, marks ok to 12');
for(const[m,N]of[[5,4],[7,5],[5,9],[7,12],[5,14]]){const o=Z.omega(m,N),u=new Set(o.rows.flat().map(q=>key(q[0])+'|'+q[1]));as(u.size===spt(N)&&o.rows.length*m===spt(N),'omega');console.log(m,N,'rows',o.first.length,'deleted',o.blocks.length,'below',o.below,'cycles',o.rows.length,'spt',spt(N));if(N<9)o.rows.forEach(r=>console.log('  '+r.map(q=>key(q[0])+'['+q[1]+']').join('  ')));if(N===9)o.rows.forEach((r,i)=>console.log(i+1,r.map(q=>key(q[0])+'['+q[1]+']').join('  ')))}
