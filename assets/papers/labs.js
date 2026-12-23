// Hands-on activities shared by the readers. Every number shown is calculated live.
(() => {
'use strict';
const NS='http://www.w3.org/2000/svg';
const C={teal:'#006f68',ink:'#19324e',plum:'#6545a7',rust:'#ae4325',pale:'#e1e9f1',mint:'#b6ebdb',gold:'#ffdb8e',white:'#ffffff',grey:'#8a9bab',red:'#b3261e',blue:'#2563b8'};
const range=(a,b)=>Array.from({length:Math.max(0,b-a+1)},(_,i)=>a+i);
const sum=a=>a.reduce((x,y)=>x+y,0);
const signed=n=>n<0?'−'+(-n):''+n;
const sup=n=>String(n).replace(/\d/g,d=>'⁰¹²³⁴⁵⁶⁷⁸⁹'[d]).replace('-','⁻');
const sub=n=>String(n).replace(/\d/g,d=>'₀₁₂₃₄₅₆₇₈₉'[d]);

/* ---------- calculations ---------- */
const M={};
M.partitions=(n,max=n)=>{if(!n)return [[]];const out=[];for(let a=Math.min(n,max);a>0;a--)for(const r of M.partitions(n-a,a))out.push([a,...r]);return out};
M.conj=p=>range(1,p[0]||0).map(j=>p.filter(x=>x>=j).length);
M.rank=p=>(p[0]||0)-p.length;
M.crank=p=>{const w=p.filter(x=>x===1).length;return w?p.filter(x=>x>w).length-w:p[0]||0};
M.bg=p=>sum(p.map((len,r)=>sum(range(0,len-1).map(c=>(r+c)%2?-1:1))));
M.perms=n=>{const out=[],go=(a,left)=>{if(!left.length)out.push(a);left.forEach((v,i)=>go([...a,v],left.filter((_,j)=>j!==i)))};go([],range(1,n));return out};
M.inv=w=>{let k=0;for(let i=0;i<w.length;i++)for(let j=i+1;j<w.length;j++)if(w[i]>w[j])k++;return k};
M.des=w=>range(1,w.length-1).filter(i=>w[i-1]>w[i]);
M.cycles=w=>{const seen=[],out=[];w.forEach((_,i)=>{if(seen[i])return;const c=[];for(let j=i;!seen[j];j=w[j]-1){seen[j]=1;c.push(j+1)}out.push(c)});return out};
M.padd=(a,b,k=1)=>range(0,Math.max(a.length,b.length)-1).map(i=>(a[i]||0)+k*(b[i]||0));
M.pmul=(a,b)=>{const c=Array(a.length+b.length-1).fill(0);a.forEach((x,i)=>b.forEach((y,j)=>c[i+j]+=x*y));return c};
M.binom=(n,k)=>{if(k<0||k>n)return 0;let r=1;for(let i=1;i<=k;i++)r=r*(n-k+i)/i;return Math.round(r)};
M.qfact=n=>range(1,n).reduce((p,k)=>M.pmul(p,Array(k).fill(1)),[1]);
M.alt=(k,m)=>{let s=[0];for(let i=0;i<=k;i++)s=M.padd(s,M.qfact(m-i),(i%2?-1:1)*M.binom(k,i));while(s.length>1&&!s.at(-1))s.pop();return s};
M.qbinom=(k,l)=>{const c=Array(k*l+1).fill(0);const go=(r,max,a)=>{if(!r){c[a]++;return}for(let x=0;x<=max;x++)go(r-1,x,a+x)};go(k,l,0);return c};
M.rsk=w=>{const P=[],Q=[];w.forEach((x,t)=>{let r=0;for(;;r++){if(!P[r]){P[r]=[x];Q[r]=[t+1];return}const j=P[r].findIndex(y=>y>x);if(j<0){P[r].push(x);Q[r].push(t+1);return}[x,P[r][j]]=[P[r][j],x]}});return {P,Q}};
// Largest set of positions that splits into k rising (or falling) runs: by Dilworth, no opposite run longer than k.
M.greene=(w,k,falling)=>{let best=[];const n=w.length;for(let m=0;m<1<<n;m++){const idx=range(0,n-1).filter(i=>m>>i&1);if(idx.length<=best.length)continue;const L=[];let top=0;idx.forEach((i,a)=>{L[a]=1;for(let b=0;b<a;b++)if(falling?w[idx[b]]<w[i]:w[idx[b]]>w[i])L[a]=Math.max(L[a],L[b]+1);top=Math.max(top,L[a])});if(top<=k)best=idx.map((i,a)=>[i,L[a]])}return best};
// Fillings of a Young diagram, rows listed from the bottom, with the Haglund–Haiman–Loehr statistics.
M.fill=(mu,f)=>{const co=M.conj(mu),des=[];let maj=0,inv=0,arms=0;
 mu.forEach((len,r)=>{for(let c=0;c<len;c++)if(r&&f[r][c]>f[r-1][c]){des.push([r,c]);maj+=co[c]-r;arms+=len-c-1}});
 const pairs=[];
 mu.forEach((len,r)=>{for(let c=0;c<len;c++){for(let d=c+1;d<len;d++)if(f[r][c]>f[r][d])pairs.push([[r,c],[r,d]]);if(r)for(let d=0;d<c;d++)if(f[r][c]>f[r-1][d])pairs.push([[r,c],[r-1,d]])}});
 return {des,maj,inv:pairs.length-arms,pairs}};
M.fillTable=mu=>{const n=sum(mu),t={};for(const w of M.perms(n)){let k=0;const f=mu.map(l=>w.slice(k,k+=l)),{maj,inv}=M.fill(mu,f);t[inv+','+maj]=(t[inv+','+maj]||0)+1}return t};
M.stirq=(n,k)=>{if(n===0)return k===0?[1]:[0];if(k<1||k>n)return [0];return M.padd(M.pmul(Array(k).fill(1),M.stirq(n-1,k)),M.stirq(n-1,k-1))};
M.supHilb=(n,k)=>{const r=M.pmul(M.qfact(k),M.stirq(n,k));while(r.length>1&&!r.at(-1))r.pop();return r};
M.mutate=(B,k)=>B.map((r,i)=>r.map((b,j)=>i===k||j===k?-b:b+(Math.abs(B[i][k])*B[k][j]+B[i][k]*Math.abs(B[k][j]))/2));
M.reach=B=>{const n=B.length,R=B.map(r=>r.map(x=>x>0));for(let k=0;k<n;k++)for(let i=0;i<n;i++)for(let j=0;j<n;j++)if(R[i][k]&&R[k][j])R[i][j]=true;return R};
M.covering=(B,alive)=>{const R=M.reach(B),n=B.length,cyc=i=>R[i][i],out=[];for(let i=0;i<n;i++)for(let j=0;j<n;j++)if(B[i][j]>0){const before=range(0,n-1).some(v=>cyc(v)&&(v===i||R[v][i])),after=range(0,n-1).some(v=>cyc(v)&&(v===j||R[j][v]));if(!(before&&after))out.push([i,j])}return out};
M.colourings=(n,edges,q)=>{let c=0;const col=[];const go=i=>{if(i===n){c++;return}for(let x=0;x<q;x++){if(edges.some(([a,b])=>b===i&&col[a]===x||a===i&&b<i&&col[b]===x))continue;col[i]=x;go(i+1)}};go(0);return c};
M.stable=(n,edges)=>{const c=[];for(let m=0;m<1<<n;m++)if(!edges.some(([a,b])=>m>>a&1&&m>>b&1)){const k=range(0,n-1).filter(i=>m>>i&1).length;c[k]=(c[k]||0)+1}return c};
M.clawIn=(n,edges)=>{const adj=(a,b)=>edges.some(([x,y])=>x===a&&y===b||x===b&&y===a);for(let v=0;v<n;v++){const N=range(0,n-1).filter(u=>adj(u,v));for(const a of N)for(const b of N)for(const c of N)if(a<b&&b<c&&!adj(a,b)&&!adj(a,c)&&!adj(b,c))return [v,a,b,c]}return null};
// Number of different real roots, by a Sturm chain with exact fractions kept as scaled integers.
M.realRoots=c=>{let p=c.map(BigInt);while(p.length>1&&p.at(-1)===0n)p.pop();if(p.length<2)return 0;
 const trim=a=>{while(a.length>1&&a.at(-1)===0n)a.pop();return a},abs=x=>x<0n?-x:x,gcd=(a,b)=>b?gcd(b,a%b):a;
 const red=a=>{const g=a.reduce((x,y)=>gcd(x,abs(y)),0n);return g>1n?a.map(x=>x/g):a};
 const rem=(a,b)=>{a=[...a];while(a.length>=b.length&&a.some(x=>x)){const l=abs(b.at(-1)),s=b.at(-1)<0n?-1n:1n,q=a.at(-1)*s,d=a.length-b.length;a=a.map((x,i)=>x*l-(i>=d?q*b[i-d]:0n));a.pop();trim(a);if(!a.length)a=[0n]}return trim(a)};
 const seq=[p,p.slice(1).map((x,i)=>x*BigInt(i+1))];while(seq.at(-1).length>1){const r=red(rem(seq.at(-2),seq.at(-1)).map(x=>-x));if(r.every(x=>!x))break;seq.push(r)}
 const ch=v=>{const s=v.filter(x=>x);return s.slice(1).filter((x,i)=>(x<0n)!==(s[i]<0n)).length};
 return ch(seq.map(a=>a.length%2?a.at(-1):-a.at(-1)))-ch(seq.map(a=>a.at(-1)))};
// Are all roots real, counted with repeats? Divide out repeated factors through the square-free count.
M.allReal=c=>{const deg=c.length-1;let p=c.slice(),total=0,guard=0;const f=a=>{while(a.length>1&&Math.abs(a.at(-1))<1e-9)a.pop();return a};
 while(p.length>1&&guard++<9){const r=M.realRoots(p);total+=r;const g=M.pgcd(p,p.slice(1).map((x,i)=>x*(i+1)));if(g.length<2)break;p=g}return total===deg};
M.pgcd=(a,b)=>{let p=a.map(BigInt),q=b.map(BigInt);const abs=x=>x<0n?-x:x,gcd=(x,y)=>y?gcd(y,x%y):x,trim=v=>{while(v.length&&v.at(-1)===0n)v.pop();return v},red=v=>{const g=v.reduce((x,y)=>gcd(x,abs(y)),0n);return g>1n?v.map(x=>x/g):v};trim(p);trim(q);
 while(q.length){while(p.length>=q.length){const l=q.at(-1),k=p.at(-1),d=p.length-q.length;p=trim(p.map((x,i)=>x*l-(i>=d?k*q[i-d]:0n)));p=red(p)}[p,q]=[q,p]}return red(p).map(Number)};
M.perm3=A=>sum(M.perms(3).map(w=>A[0][w[0]-1]*A[1][w[1]-1]*A[2][w[2]-1]));
M.perShift=A=>{let p=[0];for(const w of M.perms(3))p=M.padd(p,[0,1,2].reduce((q,i)=>M.pmul(q,[A[i][w[i]-1],1]),[1]));return p};
M.hFromF=f=>{const d=f.length-1;return range(0,d).map(j=>sum(range(0,j).map(i=>((j-i)%2?-1:1)*M.binom(d-i,j-i)*f[i])))};
M.gamma=h=>{const d=h.length-1;let r=[...h];const g=[];for(let i=0;i<=d/2;i++){g[i]=r[i];range(0,d-2*i).forEach(j=>r[i+j]-=g[i]*M.binom(d-2*i,j))}return g};
M.legendre=(a,p)=>{for(let x=1;x<p;x++)if(x*x%p===a%p)return 1;return -1};
M.core=(p,t)=>{const m=Math.ceil(Math.max(p.length,1)/t)*t,beta=range(0,m-1).map(i=>(p[i]||0)+m-1-i);return {m,beads:new Set(beta)}};
M.fromBeads=b=>{const s=[...b].sort((x,y)=>y-x);return s.map((v,i)=>v-(s.length-1-i)).filter(x=>x>0)};

/* ---------- drawing and controls ---------- */
const LAB={};
function lab(key,title,hint,h,make){LAB[key]={key,title,hint,h,make}}
function mount(box,key,opt={}){
 const def=LAB[key];box.classList.add('lab');box.dataset.lab=key;
 const el=(t,c,p)=>{const n=document.createElement(t);if(c)n.className=c;(p||box).append(n);return n};
 if(!opt.bare)el('h4','lab-title').textContent=opt.title||def.title;
 el('p','lab-hint').textContent=opt.hint||def.hint;
 const top=el('div','lab-row'),svg=document.createElementNS(NS,'svg');box.append(svg);
 svg.setAttribute('viewBox','0 0 320 '+def.h);svg.setAttribute('role','group');svg.setAttribute('aria-label',opt.title||def.title);
 const low=el('div','lab-row'),out=el('output','lab-out');out.setAttribute('aria-live','polite');
 let draw=()=>{},keyed=-1,taps=0,fresh=true;
 const node=(t,a,p=svg)=>{const n=document.createElementNS(NS,t);for(const k in a)n.setAttribute(k,a[k]);p.append(n);return n};
 function hit(n,tap,name){if(!tap)return n;const i=taps++;n.setAttribute('class','tap');n.setAttribute('role','button');n.setAttribute('tabindex','0');n.setAttribute('aria-label',name||'Change');
  n.addEventListener('click',()=>{keyed=-1;tap();redraw()});n.addEventListener('keydown',e=>{if(e.key==='Enter'||e.key===' '){e.preventDefault();e.stopPropagation();keyed=i;tap();redraw()}});if(i===keyed)queueMicrotask(()=>n.focus({preventScroll:true}));return n}
 const text=(x,y,s,c='ink',size=14,anchor='middle',p=svg)=>{const n=node('text',{x,y,fill:C[c]||c,'font-size':size,'text-anchor':anchor,'dominant-baseline':'central','font-weight':600},p);n.textContent=s;return n};
 const u={opt,C,node,text,again:()=>redraw(),
  line:(x1,y1,x2,y2,c='grey',w=2,dash)=>node('line',{x1,y1,x2,y2,stroke:C[c]||c,'stroke-width':w,'stroke-linecap':'round',...(dash?{'stroke-dasharray':dash}:{})}),
  path:(d,c='teal',w=2.5,fill='none')=>node('path',{d,stroke:C[c]||c,'stroke-width':w,fill:C[fill]||fill,'stroke-linejoin':'round','stroke-linecap':'round'}),
  arrow(x1,y1,x2,y2,c='ink',w=2.5,gap=0){const a=Math.atan2(y2-y1,x2-x1);x1+=gap*Math.cos(a);y1+=gap*Math.sin(a);x2-=gap*Math.cos(a);y2-=gap*Math.sin(a);u.line(x1,y1,x2,y2,c,w);for(const b of [a+.5,a-.5])u.line(x2,y2,x2-10*Math.cos(b),y2-10*Math.sin(b),c,w)},
  box(x,y,w,h,fill='pale',o={}){const g=node('g',{});node('rect',{x,y,width:w,height:h,rx:o.rx??5,fill:C[fill]||fill,...(o.edge?{stroke:C[o.edge]||o.edge,'stroke-width':o.ew||2}:{})},g);if(o.t!=null)text(x+w/2,y+h/2+.5,o.t,o.tc||(['pale','mint','gold','white'].includes(fill)?'ink':'white'),o.size||14,'middle',g);return hit(g,o.tap,o.name)},
  dot(x,y,r,fill='teal',o={}){const g=node('g',{});if(o.tap&&r<17)node('circle',{cx:x,cy:y,r:17,fill:'transparent'},g);node('circle',{cx:x,cy:y,r,fill:C[fill]||fill,...(o.edge?{stroke:C[o.edge]||o.edge,'stroke-width':o.ew||2.5}:{})},g);if(o.t!=null)text(x,y+.5,o.t,o.tc||(['pale','mint','gold','white'].includes(fill)?'ink':'white'),o.size||14,'middle',g);return hit(g,o.tap,o.name)},
  bars(v,o={}){const x0=o.x??12,w=o.w??296,y=o.y,h=o.h,mx=Math.max(1,...v),mn=Math.min(0,...v),k=h/(mx-mn),z=y-h+mx*k,s=w/v.length,few=s>=15;
   u.line(x0,z,x0+w,z,'grey',1);v.forEach((a,i)=>{const H=Math.abs(a)*k,c=o.colour?o.colour(i,a):a<0?'red':'teal';if(a)node('rect',{x:x0+i*s+s*.1,y:a>0?z-H:z,width:s*.8,height:Math.max(1,H),rx:Math.min(3,s*.2),fill:C[c]||c});
    if(few&&(a||o.zero))text(x0+i*s+s/2,a<0?z-9:z-H-8,signed(a),a<0?'red':'ink',Math.min(12,s*.55));if(o.labels&&(few||i%Math.ceil(22/s)===0))text(x0+i*s+s/2,y+13,o.labels[i],'ink',Math.min(12,few?s*.5:11))})},
  btn(label,fn,p=low){const b=el('button','',p);b.type='button';b.textContent=label;b.onclick=()=>{fn(b);redraw()};return b},
  pick(label,opts,val,fn){const w=el('label','',top),s=el('select','',w);w.prepend(label+' ');opts.forEach(([v,t])=>s.add(new Option(t,v,false,String(v)===String(val))));s.onchange=()=>{fn(s.value);redraw()};return s},
  slide(label,min,max,val,fn){const w=el('label','lab-slide',top),t=el('span','',w),r=el('input','',w),b=el('b','',w);r.type='range';r.min=min;r.max=max;r.step=1;r.value=val;t.textContent=label;b.textContent=val;r.oninput=()=>{b.textContent=r.value;fn(+r.value);redraw()};r.set=(v,m)=>{if(m!=null)r.max=m;r.value=v;b.textContent=r.value};return r},
  say(...lines){out.replaceChildren();for(const l of lines.filter(Boolean)){if(fresh&&l.done&&!l.win)continue;const p=document.createElement('p');if(typeof l==='string')p.textContent=l;else{p.className=l.done&&!fresh?'goal done':'goal';p.textContent=(l.done?fresh?'':'✓ ':'Challenge: ')+(l.done?l.win||'You did it!':l.goal)}out.append(p)}}};
 function redraw(){taps=0;svg.replaceChildren();draw()}
 draw=def.make(u);redraw();fresh=false;
 return {redraw};
}
const shapeText=p=>p.length?p.join(' + '):'nothing yet';
// A Young diagram whose cells can be tapped to grow or shrink it.
function young(u,S,o){
 const R=o.rows,K=o.cols,z=o.z,x0=o.x,y0=o.y;
 for(let r=0;r<R;r++)for(let c=0;c<K;c++){const inn=c<(S.p[r]||0),st=inn&&o.paint?o.paint(r,c):null;
  u.box(x0+c*z,y0+r*z,z-3,z-3,inn?st?.fill||'teal':'#f3f6f9',{t:inn?st?.t:'',edge:inn?null:'#d5dee7',ew:1,rx:4,size:z*.42,name:'Row '+(r+1)+', column '+(c+1),tap:()=>{
   const was=S.p[r]||0,to=c+1===was?c:c+1;for(let i=0;i<R;i++)S.p[i]=S.p[i]||0;S.p[r]=to;for(let i=0;i<r;i++)S.p[i]=Math.max(S.p[i],to);for(let i=r+1;i<R;i++)S.p[i]=Math.min(S.p[i],to);S.p=S.p.filter(x=>x)}})}
}
const mod=(a,b)=>((a%b)+b)%b;

/* ---------- partitions ---------- */
lab('partition','Build a partition','Tap a square to grow or shrink the shape. Each row is one part.',196,u=>{
 const S={p:[4,2,1],v:u.opt.view||'rank'};
 u.pick('Show',[['rank','Rank'],['crank','Crank'],['bg','Alternating signs'],['hook','Hook lengths'],['res','Diagonals mod 5'],['flip','Rows and columns']],S.v,v=>S.v=v);
 return()=>{const p=S.p,q=M.conj(p),n=sum(p),ones=p.filter(x=>x===1).length;
  young(u,S,{rows:6,cols:8,z:32,x:32,y:3,paint:(r,c)=>({
   rank:{fill:r===0?c===0?'ink':'teal':c===0?'plum':'pale'},crank:{fill:p[r]===1?'rust':p[r]>ones&&ones?'teal':ones||r?'pale':'teal'},
   bg:{fill:(r+c)%2?'gold':'teal',t:(r+c)%2?'−':'+'},hook:{fill:'teal',t:p[r]-c+q[c]-r-1},res:{fill:['teal','plum','rust','blue','ink'][mod(c-r,5)],t:mod(c-r,5)},flip:{fill:r===0?'teal':'pale',t:c+1}})[S.v]});
  const facts={rank:['Rank = longest row − number of rows = '+(p[0]||0)+' − '+p.length+' = '+signed(M.rank(p))+'.',{goal:'Make a shape with rank 0 and at least 7 squares.',done:n>6&&M.rank(p)===0}],
   crank:[ones?'There '+(ones===1?'is one 1':'are '+ones+' ones')+'. Parts bigger than '+ones+': '+p.filter(x=>x>ones).length+'. Crank = '+p.filter(x=>x>ones).length+' − '+ones+' = '+signed(M.crank(p))+'.':'No ones, so the crank is the largest part, '+(p[0]||0)+'.',{goal:'Make the crank equal −2.',done:M.crank(p)===-2}],
   bg:['Pluses minus minuses = '+signed(M.bg(p))+'. This is the BG-rank.',{goal:'Make the signed total equal 2.',done:M.bg(p)===2}],
   hook:['Each number counts the squares to the right, the squares below, and the square itself.',{goal:'Make a shape with a hook length of 9.',done:p.some((l,r)=>range(0,l-1).some(c=>l-c+q[c]-r-1===9))}],
   res:['Each label is (column − row) mod 5. A diagonal always keeps one label.',{goal:'Use every label exactly the same number of times.',done:n>0&&new Set(range(0,4).map(k=>sum(p.map((l,r)=>range(0,l-1).filter(c=>mod(c-r,5)===k).length)))).size===1}],
   flip:['Reading down the columns gives '+shapeText(q)+'. That is the conjugate partition.',{goal:'Make a shape that equals its own conjugate, with at least 8 squares.',done:n>7&&p.join()===q.join()}]}[S.v];
  u.say(shapeText(p)+' = '+n+'. ',...facts)}
});
lab('sorting','Sort every partition','Choose a whole number, then sort all its partitions by a score.',190,u=>{
 const S={n:u.opt.n||8,k:u.opt.stat||'crank',m:u.opt.m??5};
 u.slide('Number n',2,20,S.n,v=>S.n=v);u.pick('Score',[['rank','Rank'],['crank','Crank'],['bg','BG-rank']],S.k,v=>S.k=v);u.pick('Group by',[[0,'Exact score'],[5,'Score mod 5'],[7,'Score mod 7'],[11,'Score mod 11']],S.m,v=>S.m=+v);
 return()=>{const all=M.partitions(S.n),f=M[S.k],v=all.map(f);let L=S.m?range(0,S.m-1):range(Math.min(...v),Math.max(...v));const c=L.map(x=>v.filter(y=>S.m?mod(y,S.m)===x:y===x).length);
  u.bars(c,{y:168,h:140,labels:L.map(signed),zero:1});const eq=S.m&&new Set(c).size===1;
  u.say(S.n+' has '+all.length+' partitions.',eq?'Every bar is '+c[0]+'. The score splits them into '+S.m+' equal piles!':S.m?'The piles are not all equal.':'Look at the shape. The bars match when you flip left and right'+(S.k==='bg'?' only sometimes.':'.'),{goal:'Find an n where the crank mod 5 makes five equal piles.',done:S.k==='crank'&&S.m===5&&eq,win:'Equal piles. This works for 4, 9, 14 and 19, which explains Ramanujan’s rule about multiples of 5.'})}
});
lab('abacus','Slide beads, peel strips','Tap a bead to slide it up one place. Each slide removes a strip of five squares from the shape.',214,u=>{
 let b;const start=p=>b=M.core(p,5).beads;const sets=[[8,5,3,2,1],[7,4,4,1,1],[6,6,3,2]];let k=0;start(sets[0]);
 u.btn('New shape',()=>start(sets[++k%3]));u.btn('Slide all the way up',()=>{for(let go=1;go;){go=0;for(const x of [...b])if(x>4&&!b.has(x-5)){b.delete(x);b.add(x-5);go=1}}});
 return()=>{const p=M.fromBeads(b);u.box(0,0,142,16,'ink',{rx:3});range(0,4).forEach(c=>{u.line(15+c*28,16,15+c*28,200,'grey',2)});
  range(0,29).forEach(x=>{const X=15+x%5*28,Y=32+Math.floor(x/5)*32;if(b.has(x)){const ok=x>4&&!b.has(x-5);u.dot(X,Y,12,ok?'teal':'grey',{t:x,size:11,...(ok?{tap:()=>{b.delete(x);b.add(x-5)},name:'Slide bead '+x+' up'}:{})})}});
  const z=Math.min(20,Math.floor(160/Math.max(p[0]||1,p.length)));p.forEach((l,r)=>range(0,l-1).forEach(c=>u.box(158+c*z,20+r*z,z-2,z-2,['teal','plum','rust','blue','ink'][mod(c-r,5)],{rx:2})));
  const stuck=[...b].every(x=>x<5||b.has(x-5));u.say('Shape: '+(p.length?shapeText(p)+' = '+sum(p):'empty, 0 squares')+'.',{goal:'Slide until no green bead is left.',done:stuck,win:'No more strips of five can come off. What is left is called the 5-core. It never depends on the order you choose!'})}
});
lab('euler','Mix the factors','Tap a factor. Green divides by it, so parts of that size may repeat. Red multiplies by it. Grey leaves it out.',214,u=>{
 const S=(u.opt.on||[1,1,1,0,0,0,0,0]).slice();
 return()=>{let c=Array(25).fill(0);c[0]=1;S.forEach((s,i)=>{const k=i+1;if(s===1)for(let j=k;j<25;j++)c[j]+=c[j-k];if(s===3)for(let j=24;j>=k;j--)c[j]-=c[j-k]});
  range(0,7).forEach(i=>{const s=S[i];u.box(6+i*39,2,36,34,s===3?'red':s?'teal':'pale',{t:'1−q'+(i?sup(i+1):''),size:10,name:'Factor 1 minus q to the '+(i+1),tap:()=>S[i]=s===3?0:s?3:1})});
  u.bars(c,{y:196,h:c.some(x=>x<0)?128:134,labels:range(0,24)});const neg=c.findIndex(x=>x<0);
  u.say(neg<0?'Every count shown is zero or more.':'The count at q'+sup(neg)+' is negative ('+signed(c[neg])+').',{goal:'Use at least one red factor and still have no negative bars.',done:S.includes(3)&&neg<0,win:'The green factors made up for the red one. Many positivity theorems are about exactly this balance.'})}
});

/* ---------- polynomials and lists ---------- */
lab('boxpath','Fill a box','Tap squares to change the green shape. The path along its edge goes from one corner of the box to the other.',210,u=>{
 let S={p:[3,1]},k=u.opt.k||3,l=u.opt.l||4;
 u.slide('Rows',1,4,k,v=>{k=v;S.p=S.p.slice(0,k)});u.slide('Columns',1,5,l,v=>{l=v;S.p=S.p.map(x=>Math.min(x,l))});
 return()=>{const z=Math.min(30,Math.floor(100/k));young(u,S,{rows:k,cols:l,z,x:12,y:6});const a=sum(S.p),c=M.qbinom(k,l);let d='M'+(10+l*z)+' 4';for(let r=0;r<k;r++)d+='H'+(10+(S.p[r]||0)*z)+'V'+(4+(r+1)*z);d+='H10';u.path(d,'rust',4);
  const x=190;u.text(x+50,22,'Green: '+a);u.text(x+50,44,'Left over: '+(k*l-a),'grey');u.text(x+50,66,'Total: '+k*l);
  u.bars(c,{y:188,h:60,labels:range(0,k*l),colour:i=>i===a?'rust':i===k*l-a?'plum':'teal'});
  u.say('The bars count the shapes of each size that fit. '+sum(c)+' shapes fit in all, and '+c[a]+' of them have '+a+' squares.','The leftover squares, turned upside down, make a partner shape. That is why size '+a+' and size '+(k*l-a)+' have equal bars.',{goal:'Find a shape that is exactly half the box.',done:2*a===k*l})}
});
lab('logcon','Test a list of numbers','Move the sliders. Each middle number is squared, then compared with its two neighbours multiplied.',170,u=>{
 const a=(u.opt.list||[1,4,6,4,1]).slice(),names=['1st','2nd','3rd','4th','5th'];const s=a.map((v,i)=>u.slide(names[i],0,12,v,x=>a[i]=x));
 u.btn('Make a dip',()=>[2,7,4,7,2].forEach((v,i)=>{a[i]=v;s[i].set(v)}));u.btn('One peak, but fails',()=>[1,2,9,10,2].forEach((v,i)=>{a[i]=v;s[i].set(v)}));
 return()=>{const ok=i=>a[i]*a[i]>=a[i-1]*a[i+1];u.bars(a,{y:112,h:88,zero:1,colour:i=>i===0||i===4||ok(i)?'teal':'red'});[1,2,3].forEach(i=>u.text(42+i*59.2,134,a[i]+'² '+(ok(i)?'≥':'<')+' '+a[i-1]+'×'+a[i+1],ok(i)?'teal':'red',13));[1,2,3].forEach(i=>u.text(42+i*59.2,152,a[i]*a[i]+(ok(i)?' ≥ ':' < ')+a[i-1]*a[i+1],'ink',12));
  let k=1;while(k<5&&a[k]>=a[k-1])k++;while(k<5&&a[k]<=a[k-1])k++;const uni=k===5,lc=[1,2,3].every(ok);
  u.say(lc?'All three tests pass. The list is log-concave.':'A red bar fails its test. The list is not log-concave.',uni?'It rises and then falls, so it is unimodal.':'It dips and rises again, so it is not unimodal.',{goal:'Make a list with one peak that still fails a test.',done:uni&&!lc})}
});
lab('altfact','Add, subtract, stay positive','Pick k and m. The bars are the coefficients of the alternating sum of q-factorials.',178,u=>{
 let k=3,m=4,sm;u.slide('k',1,4,k,v=>{k=v;if(m<k){m=k}sm.min=k;sm.set(m)});sm=u.slide('m',3,8,m,v=>m=v);
 return()=>{const c=M.alt(k,m);u.bars(c,{y:156,h:130,labels:range(0,c.length-1)});const neg=c.filter(x=>x<0).length,safe=m>=2*k-1;
  u.say(range(0,k).map(i=>(i?i%2?' − ':' + ':'')+(M.binom(k,i)>1?M.binom(k,i)+'×':'')+'['+(m-i)+']!').join('')+'. At q = 1 this is '+sum(c)+'.',neg?neg+(neg===1?' coefficient is':' coefficients are')+' negative.':'No coefficient is negative.',safe?'Here m ≥ 2k − 1, so the theorem promises no negatives.':'Here m is less than 2k − 1, so the theorem makes no promise.',{goal:'With k = 4, find the smallest m that has no red bars.',done:k===4&&m===7,win:'m = 7 = 2×4 − 1, exactly the edge given by the theorem.'})}
});
lab('zeros','Find where the curve hits zero','Tap a number to raise it. The curve uses the permanent, with x added to every square.',236,u=>{
 let A=[[4,3,5],[2,2,3],[0,1,1]];const T=(r,c)=>()=>A[r][c]=(A[r][c]+1)%7;
 u.btn('Sort each column',()=>{for(let c=0;c<3;c++){const v=[0,1,2].map(r=>A[r][c]).sort((a,b)=>b-a);v.forEach((x,r)=>A[r][c]=x)}});u.btn('Break the order',()=>A=[[6,0,0],[0,6,0],[0,0,6]]);
 return()=>{const p=M.perShift(A),f=x=>p.reduceRight((s,a)=>s*x+a,0),sorted=[0,1,2].every(c=>A[0][c]>=A[1][c]&&A[1][c]>=A[2][c]);
  A.forEach((R,r)=>R.forEach((v,c)=>u.box(6+c*36,6+r*36,33,33,'mint',{t:v+'',tap:T(r,c),name:'Entry '+(r+1)+','+(c+1)+' is '+v})));
  const lo=-8,hi=2,X=x=>124+(x-lo)/(hi-lo)*190,mx=Math.max(...range(0,60).map(i=>Math.abs(f(-6.5+i*.11))),1)/1.1,Y=v=>110-Math.max(-1.05,Math.min(1.05,v/mx*3))*96;
  u.line(124,110,314,110,'grey',1);for(let x=lo;x<=hi;x+=2)u.text(X(x),222,signed(x),'grey',11);u.path(range(0,400).map(i=>{const x=lo+(hi-lo)*i/400;return Math.abs(f(x)/mx*3)>1.05?'':X(x).toFixed(1)+' '+Y(f(x)).toFixed(1)}).join('|').split(/\|{2,}/).map(q=>q.replace(/^\||\|$/g,'')).filter(Boolean).map(q=>'M'+q.replaceAll('|','L')).join(''),'plum',2.5);
  let n=0;for(let i=0;i<4000;i++){const a=lo+(hi-lo)*i/4000,b=lo+(hi-lo)*(i+1)/4000;if(f(a)===0||f(a)*f(b)<0){n++;u.dot(X(a),110,5,'rust')}}
  const real=M.allReal(p);u.say('Permanent of (A + x) = '+[3,2,1,0].map(i=>p[i]+(i?'x'+(i>1?sup(i):''):'')).join(' + ')+'.',sorted?'Every column goes down or stays level, so the theorem promises real zeros only.':'Some column is out of order, so the theorem makes no promise.',real?'All three zeros are real (a touching zero counts more than once).':'Only '+M.realRoots(p)+' real zero. The other two are complex numbers.',{goal:'Find a table whose zeros are not all real.',done:!real,win:'Notice that a column is out of order. It has to be!'})}
});

/* ---------- permutations ---------- */
const wordRow=(u,w,y,on,o={})=>{const n=w.length,s=o.s||Math.min(44,300/n),x0=160-n*s/2;w.forEach((v,i)=>u.box(x0+i*s+2,y,s-4,o.h||34,o.fill?o.fill(i):on.p===i?'gold':'teal',{t:v,tc:on.p===i?'ink':null,name:'Position '+(i+1)+', value '+v,tap:()=>{if(on.p==null)on.p=i;else{if(on.p!==i)[w[on.p],w[i]]=[w[i],w[on.p]];on.p=null}}}));return i=>x0+i*s+s/2};
lab('perm','Shuffle and count','Tap two numbers to swap them.',196,u=>{
 const w=(u.opt.w||[3,1,4,2,5]).slice(),on={p:null};u.btn('Put in order',()=>w.sort((a,b)=>a-b));u.btn('Reverse',()=>w.reverse());
 return()=>{const n=w.length,X=wordRow(u,w,156,on),D=M.des(w);const Y=v=>140-v*(118/n);for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)if(w[i]>w[j])u.line(X(i),Y(w[i]),X(j),Y(w[j]),'rust',1.5,'3 5');w.forEach((v,i)=>u.dot(X(i),Y(v),10,D.includes(i+1)?'plum':'teal',{t:v,size:11}));
  const k=M.inv(w),mx=n*(n-1)/2;u.say('Dotted lines join out-of-order pairs: '+k+' inversions out of a possible '+mx+'.','Purple dots are bigger than the next number: descents at '+(D.join(', ')||'none')+'.',{goal:'Get exactly '+Math.floor(mx/2)+' inversions with only 1 descent.',done:k===Math.floor(mx/2)&&D.length===1})}
});
lab('circle','Descents round a circle','Tap two numbers to swap them. Rotate moves every number one place on.',232,u=>{
 let w=(u.opt.w||[2,5,1,4,3]).slice();const on={p:null};u.btn('Rotate one place',()=>{w.unshift(w.pop())});
 return()=>{const n=w.length,P=i=>[160+78*Math.sin(2*Math.PI*i/n),104-78*Math.cos(2*Math.PI*i/n)],set=[];w.forEach((v,i)=>{const [a,b]=P(i),[c,d]=P((i+1)%n),down=v>w[(i+1)%n];if(down)set.push(i+1);u.arrow(a,b,c,d,down?'plum':'grey',down?3.5:1.5,21)});
  w.forEach((v,i)=>{const [a,b]=P(i);u.dot(a,b,18,on.p===i?'gold':i?'teal':'ink',{t:v,name:'Place '+(i+1)+', value '+v,tap:()=>{if(on.p==null)on.p=i;else{if(on.p!==i)[w[on.p],w[i]]=[w[i],w[on.p]];on.p=null}}})});u.text(160,104,w.join(' '),'ink',15);u.text(160,216,'Drops: '+set.join(', '),'plum',14);
  u.say('A purple arrow marks a drop. Reading along a line gives '+(M.des(w).join(', ')||'no drops')+'. Closing the circle '+(set.includes(n)?'adds place '+n:'adds nothing')+'.','Rotating moves every drop one place on. There is always at least one drop, and never a drop at every place.',{goal:'Arrange the numbers so the circle has exactly 1 drop.',done:set.length===1})}
});
lab('cycles','Join and split loops','Tap two circles to swap where their arrows go.',222,u=>{
 let w=(u.opt.w||[2,3,1,5,4,6]).slice();const on={p:null},cols=['teal','plum','rust','blue','ink','grey'];
 return()=>{const n=w.length,cy=M.cycles(w),P=i=>[160+84*Math.sin(2*Math.PI*i/n),106-84*Math.cos(2*Math.PI*i/n)];
  cy.forEach((c,k)=>c.forEach(a=>{const [x,y]=P(a-1),[s,t]=P(w[a-1]-1);if(w[a-1]===a)u.node('circle',{cx:160+108*Math.sin(2*Math.PI*(a-1)/n),cy:106-108*Math.cos(2*Math.PI*(a-1)/n)*.93,r:9,fill:'none',stroke:C[cols[k]],'stroke-width':2.5});else{const mx=(x+s)/2+(t-y)*.13,my=(y+t)/2-(s-x)*.13,a1=Math.atan2(t-my,s-mx),ex=s-19*Math.cos(a1),ey=t-19*Math.sin(a1);u.path('M'+x+' '+y+'Q'+mx+' '+my+' '+ex+' '+ey,cols[k]);for(const b of [a1+.5,a1-.5])u.line(ex,ey,ex-9*Math.cos(b),ey-9*Math.sin(b),cols[k],2.5)}}));
  cy.forEach((c,k)=>c.forEach(a=>{const [x,y]=P(a-1);u.dot(x,y,16,on.p===a-1?'gold':cols[k],{t:a,name:'Circle '+a+' points to '+w[a-1],tap:()=>{const i=a-1;if(on.p==null)on.p=i;else{if(on.p!==i)[w[on.p],w[i]]=[w[i],w[on.p]];on.p=null}}})}));
  const type=cy.map(c=>c.length).sort((a,b)=>b-a);u.say('Loops: '+cy.map(c=>'('+c.join(' ')+')').join(' ')+'. Cycle type: '+type.join(' + ')+' = '+n+'.','Every swap either joins two loops into one or splits one loop into two.',{goal:'Make one single loop through all '+n+' circles.',done:cy.length===1})}
});
lab('classdrops','Sort one family of shuffles','Pick the loop lengths. The bars show how many of those shuffles have each number of drops.',176,u=>{
 const ts=M.partitions(6);let t=u.opt.t||'3,2,1';const memo={};for(const w of M.perms(6)){const k=M.cycles(w).map(c=>c.length).sort((a,b)=>b-a).join();(memo[k]||=Array(6).fill(0))[M.des(w).length]++}
 u.pick('Loop lengths',ts.map(p=>[p.join(),p.join(' + ')]),t,v=>t=v);
 return()=>{const p=t.split(',').map(Number),r=p[0],same=p.every(x=>x===r),sqf=range(2,r).every(d=>r%(d*d)),bad=same&&sqf;u.bars(memo[t],{y:154,h:128,labels:range(0,5),zero:1,colour:()=>bad?'rust':'teal'});u.text(160,172,'','ink');
  u.say(sum(memo[t])+' shuffles of six numbers have these loop lengths.',bad?'All loops have the same length '+r+', and '+r+' has no square factor. The theorem says no circular version of the drops exists.':'The theorem says these shuffles do have a circular version of their drops.',{goal:'Find a family with no circular version.',done:bad,win:'There are only four such families for six numbers. Can you find them all?'})}
});
lab('match','Join the dots in pairs','Tap two dots to pair them.',206,u=>{
 let m=(u.opt.m||[[0,3],[1,2],[4,7],[5,6]]).map(x=>[...x]);const on={p:null},n=8,X=i=>20+i*40;u.btn('Rotate one place',()=>m=m.map(a=>a.map(x=>(x+1)%n)));
 return()=>{m=m.map(a=>[...a].sort((x,y)=>x-y)).sort((a,b)=>a[0]-b[0]);let cr=0,ne=0;const bad=new Set;m.forEach(([a,b],i)=>m.slice(i+1).forEach(([c,d],j)=>{if(a<c&&c<b&&b<d){cr++;bad.add(i);bad.add(i+1+j)}else if(a<c&&d<b)ne++}));
  m.forEach(([a,b],i)=>u.path('M'+X(a)+' 156A'+(X(b)-X(a))/2+' '+Math.min(140,(X(b)-X(a))/2*1.02)+' 0 0 1 '+X(b)+' 156',bad.has(i)?'rust':'teal',3));
  range(0,n-1).forEach(i=>u.dot(X(i),172,15,on.p===i?'gold':'ink',{t:i+1,name:'Dot '+(i+1),tap:()=>{if(on.p==null){on.p=i;return}const p=on.p;on.p=null;if(p===i)return;const a=m.find(x=>x.includes(p)),b=m.find(x=>x.includes(i));if(a===b)return;const q=a[0]===p?a[1]:a[0],r=b[0]===i?b[1]:b[0];m=m.filter(x=>x!==a&&x!==b);m.push([p,i],[q,r])}}));
  u.say(cr+(cr===1?' crossing':' crossings')+' and '+ne+(ne===1?' nested pair':' nested pairs')+'.',u.opt.text||'Orange arcs cross another arc.',{goal:'Make all six pairs of arcs cross.',done:cr===6})}
});
lab('rsk','Drop numbers into a table','Move the slider to insert the numbers one at a time. Tap two numbers to change the list.',216,u=>{
 const w=(u.opt.w||[2,6,4,1,5,3]).slice(),on={p:null};let k=w.length;u.slide('Numbers inserted',0,w.length,k,v=>k=v);
 return()=>{wordRow(u,w,4,on,{fill:i=>on.p===i?'gold':i<k?'teal':'grey'});const {P,Q}=M.rsk(w.slice(0,k)),dr=(T,x,t,hot)=>{u.text(x+66,56,t,'ink',13);T.forEach((r,i)=>r.forEach((v,j)=>u.box(x+j*24,68+i*24,22,22,v===hot?'gold':'mint',{t:v,size:13,rx:3})))};
  dr(P,12,'Values',w[k-1]);dr(Q,172,'Step it appeared',k);const L=P[0]?.length||0;
  u.say(k?'Each number goes in the top row. If it is not the biggest, it bumps the next bigger number down a row.':'Nothing inserted yet.','Top row length = longest rising run = '+L+'. Number of rows = longest falling run = '+P.length+'.',{goal:'Insert all six numbers and get a 3 by 2 rectangle.',done:k===6&&P.length===2&&P[1].length===3})}
});
lab('greene','Cover with rising and falling runs','Tap two numbers to swap them. Use the slider to allow more runs.',224,u=>{
 const w=(u.opt.w||[3,6,1,5,2,4]).slice(),on={p:null};let k=1,f=false;u.slide('Runs allowed',1,3,1,v=>k=v);u.pick('Runs must',[['','rise'],['1','fall']],'',v=>f=!!v);
 return()=>{const n=w.length,X=wordRow(u,w,184,on),Y=v=>172-v*26,best=M.greene(w,k,f),col=['teal','plum','rust'],up=range(1,6).map(j=>M.greene(w,j,false).length),dn=range(1,6).map(j=>M.greene(w,j,true).length),lam=up.map((v,i)=>v-(up[i-1]||0)).filter(x=>x),mu=dn.map((v,i)=>v-(dn[i-1]||0)).filter(x=>x);
  // Split the chosen points into runs greedily by level.
  const runs=[];best.map(b=>b[0]).forEach(i=>{const c=runs.filter(r=>f?w[r.at(-1)]>w[i]:w[r.at(-1)]<w[i]).sort((a,b)=>f?w[a.at(-1)]-w[b.at(-1)]:w[b.at(-1)]-w[a.at(-1)])[0];c?c.push(i):runs.push([i])});
  runs.forEach((r,c)=>r.slice(1).forEach((i,j)=>u.line(X(r[j]),Y(w[r[j]]),X(i),Y(w[i]),col[c],3)));w.forEach((v,i)=>{const c=runs.findIndex(r=>r.includes(i));u.dot(X(i),Y(v),11,c<0?'pale':col[c],{t:v,size:12})});
  u.say(k+(k===1?' run that '+(f?'falls':'rises'):' runs that '+(f?'fall':'rise'))+' can cover at most '+best.length+' of the '+n+' numbers.','Extra numbers gained by each new rising run: '+lam.join(', ')+'. For falling runs: '+mu.join(', ')+'.','Draw the first list as rows of squares. Its columns give the second list!',{goal:'Make a list where one rising run covers 3 and two cover all 6.',done:up[0]===3&&up[1]===6})}
});
lab('braid','Cross the strings','Press a button to cross two neighbouring strings.',226,u=>{
 let s=(u.opt.s||[1,2]).slice();const n=4,col=['teal','plum','rust','blue'];[1,2,3].forEach(i=>u.btn('Cross '+i+' and '+(i+1),()=>{if(s.length<8)s.push(i)}));u.btn('Undo',()=>s.pop());u.btn('Clear',()=>s=[]);
 return()=>{const X=i=>76+i*56,H=Math.min(40,176/Math.max(1,s.length)),pos=[0,1,2,3];const paths=pos.map(i=>'M'+X(i)+' 24');s.forEach((a,k)=>{const y=24+k*H;pos.forEach((v,i)=>{const to=i===a-1?a:i===a?a-1:i;paths[v]+='C'+X(i)+' '+(y+H/2)+' '+X(to)+' '+(y+H/2)+' '+X(to)+' '+(y+H)});[pos[a-1],pos[a]]=[pos[a],pos[a-1]]});
  paths.forEach((d,i)=>u.path(d+'V204',col[i],4));range(0,3).forEach(i=>{u.dot(X(i),13,11,col[i],{t:i+1,size:12});u.dot(X(i),213,11,col[pos[i]],{t:pos[i]+1,size:12})});
  const w=pos.map(x=>x+1),inv=M.inv(w),red=inv===s.length;u.say('Moves: '+(s.map(x=>'s'+sub(x)).join(' ')||'none')+'. Bottom order: '+w.join(' ')+'.',s.length+' crossings drawn, '+inv+' really needed.',red?'No crossing is wasted, so this word is reduced.':'Some strings cross twice. A shorter word gives the same order.',{goal:'Reverse all four strings with no wasted crossing.',done:inv===6&&red,win:'Six crossings. There are 16 different ways to do it!'})}
});
lab('bruhat','Climb the ladder of shuffles','Tap a shuffle. Everything below it lights up.',306,u=>{
 const W=M.perms(4),L=range(0,6).map(l=>W.filter(w=>M.inv(w)===l)),pos=new Map;L.forEach((row,l)=>row.forEach((w,i)=>pos.set(w.join(''),[160+(i-(row.length-1)/2)*52,286-l*45])));let at=u.opt.at||'3142';
 // v ≤ w exactly when every initial block of v, sorted, is no larger than that of w.
 const le=(v,w)=>[1,2,3].every(k=>{const a=v.slice(0,k).sort(),b=w.slice(0,k).sort();return a.every((x,i)=>x<=b[i])});
 return()=>{const w=[...at].map(Number),lit=W.filter(v=>le(v,w));for(const a of W)for(const b of W)if(M.inv(b)===M.inv(a)+1&&le(a,b)){const hot=lit.includes(a)&&lit.includes(b),[x,y]=pos.get(a.join('')),[s,t]=pos.get(b.join(''));u.line(x,y,s,t,hot?'teal':'pale',hot?1.6:1)}
  W.forEach(v=>{const k=v.join(''),[x,y]=pos.get(k);u.box(x-22,y-11,44,22,k===at?'rust':lit.includes(v)?'teal':'pale',{t:k,size:12,tap:()=>at=k,name:'Shuffle '+k})});const c=range(0,M.inv(w)).map(l=>lit.filter(v=>M.inv(v)===l).length),sym=c.join()===[...c].reverse().join();
  u.say(lit.length+' shuffles lie at or below '+at+'. Counting by level: '+c.join(', ')+'.',sym?'The list reads the same backwards.':'The list does not read the same backwards. The shape behind it has a sharp corner.',{goal:'Find both shuffles whose list is not symmetrical.',done:!sym,win:'You found '+at+'. The other special one is '+(at==='3412'?'4231':'3412')+'.'})}
});
lab('pipes','Lay the pipes','Tap a tile to switch between a cross and two bends. Follow each pipe from the left side to the top.',232,u=>{
 const n=4,z=44,x0=58,y0=30;let g=new Set(u.opt.g||['0,0','0,1']);const col=['teal','plum','rust','blue'];
 return()=>{const out=[],seen=[];range(0,n-1).forEach(r=>{let i=r,j=0,dir='E',d='M'+x0+' '+(y0+r*z+z/2);const met=[];while(i>=0&&j<n){const X=x0+j*z,Y=y0+i*z,cr=g.has(i+','+j);if(!cr){if(dir==='E'){d+='Q'+(X+z/2)+' '+(Y+z/2)+' '+(X+z/2)+' '+Y;i--;dir='N'}else{d+='Q'+(X+z/2)+' '+(Y+z/2)+' '+(X+z)+' '+(Y+z/2);j++;dir='E'}}else{met.push(i+','+j);if(dir==='E'){d+='H'+(X+z);j++}else{d+='V'+Y;i--}}}out[r]=j+1;seen[r]=met;u.path(d,col[r],4)});
  range(0,n-1).forEach(i=>range(0,n-1-i).forEach(j=>{if(i+j<n-1)u.box(x0+j*z+1,y0+i*z+1,z-2,z-2,'transparent',{edge:g.has(i+','+j)?'gold':'pale',ew:2,tap:()=>{const k=i+','+j;g.has(k)?g.delete(k):g.add(k)},name:'Row '+(i+1)+', column '+(j+1)+(g.has(i+','+j)?', cross':', bends')})}));
  range(0,3).forEach(i=>{u.dot(x0-20,y0+i*z+z/2,11,col[i],{t:i+1,size:12});u.text(x0+i*z+z/2,14,i+1,'ink',13)});const inv=M.inv(out),red=inv===g.size;const mono=range(0,2).map(i=>[...g].filter(k=>+k[0]===i).length).map((e,i)=>e?'x'+sub(i+1)+(e>1?sup(e):''):'').join('')||'1';
  u.text(278,60,'Ends at','grey',12);out.forEach((v,i)=>u.text(278,82+i*20,(i+1)+' → '+v,col[i],14));u.text(278,176,mono,'ink',17);
  u.say('The pipes give the shuffle '+out.join(' ')+'. Counting crosses by row gives '+mono+'.',red?'No two pipes cross twice, so this picture counts.':'Two pipes cross twice, so this picture does not count.',{goal:'Make the shuffle 1 4 3 2 with exactly three crosses.',done:red&&out.join('')==='1432',win:'There are five different pictures for 1432. Adding their products gives its Schubert polynomial.'})}
});

/* ---------- fillings ---------- */
const shapes=[['3','3'],['2,1','2 + 1'],['1,1,1','1 + 1 + 1'],['4','4'],['3,1','3 + 1'],['2,2','2 + 2'],['2,1,1','2 + 1 + 1'],['3,2','3 + 2'],['2,2,1','2 + 2 + 1'],['3,1,1','3 + 1 + 1']];
lab('filling','Fill the boxes and keep score','Tap a box to change its number. The bottom row is the longest.',176,u=>{
 let mu=(u.opt.mu||'3,2'),f;const fresh=()=>{let k=0;f=mu.split(',').map(l=>range(1,+l).map(()=>mod(k++*2,4)+1))};fresh();u.pick('Shape',shapes.slice(4),mu,v=>{mu=v;fresh()});u.btn('Mix it up',()=>f=f.map(r=>r.map(()=>1+Math.floor(Math.random()*4))));
 return()=>{const p=mu.split(',').map(Number),{des,maj,inv,pairs}=M.fill(p,f),z=46,y=r=>124-r*z,x=c=>20+c*z;
  p.forEach((l,r)=>range(0,l-1).forEach(c=>u.box(x(c),y(r),z-4,z-4,des.some(d=>d[0]===r&&d[1]===c)?'plum':'teal',{t:f[r][c],size:18,tap:()=>f[r][c]=f[r][c]%4+1,name:'Box holding '+f[r][c]})));
  pairs.forEach(([[a,b],[c,d]])=>u.line(x(b)+21,y(a)+34,x(d)+21,y(c)+34,'gold',2.5));u.text(250,40,'inv','ink',13);u.text(250,62,inv,'rust',24);u.text(250,96,'maj','ink',13);u.text(250,118,maj,'plum',24);u.text(250,152,[inv?'q'+(inv>1?sup(inv):''):'',maj?'t'+(maj>1?sup(maj):''):''].filter(Boolean).join(' ')||'1','ink',20);
  u.say('A purple box is bigger than the box below it. Each one adds (boxes above it + 1) to maj, so maj = '+maj+'.','Yellow lines join '+pairs.length+' out-of-order pairs. Taking away the boxes to the right of purple boxes leaves inv = '+inv+'.',{goal:'Get inv = 0 and maj = 0 without making every number the same.',done:!inv&&!maj&&new Set(f.flat()).size>1})}
});
lab('flipgrid','Flip the shape, flip the grid','Every way to fill the shape with 1, 2, 3 and so on is counted. Pick a shape and compare it with its flipped partner.',206,u=>{
 let mu=u.opt.mu||'3,1',i=null;const memo={},tab=m=>memo[m]||=M.fillTable(m.split(',').map(Number));u.pick('Shape',shapes,mu,v=>{mu=v;i=null});
 return()=>{const nu=M.conj(mu.split(',').map(Number)).join(),A=tab(mu),B=tab(nu),mx=Math.max(...[A,B].flatMap(t=>Object.keys(t).flatMap(k=>k.split(',').map(Number)))),z=Math.min(24,126/(mx+1)),big=Math.max(...Object.values(A));
  [[A,24,mu,0],[B,184,nu,1]].forEach(([T,x,m,sw])=>{u.text(x+63,12,m.split(',').join(' + '),'ink',13);u.text(x+z*(mx+1)/2,182,'inv →','grey',11);u.text(x-10,150,'maj','grey',10);range(0,mx).forEach(a=>range(0,mx).forEach(b=>{const v=T[a+','+b]||0,key=sw?b+','+a:a+','+b;u.box(x+a*z,150-b*z,z-2,z-2,v?i===key?'rust':v>big/2?'teal':'mint':'#f3f6f9',{t:v||'',size:Math.min(12,z*.5),rx:3,tap:v?()=>i=key:null,name:'inv '+a+', maj '+b+': '+v})}))});
  u.say(sum(Object.values(A))+' fillings on each side.',i?'inv = '+i.split(',')[0]+' and maj = '+i.split(',')[1]+' happens '+A[i]+(A[i]===1?' time':' times')+'. In the flipped shape the two scores trade places and the count is the same.':'Tap a number on one side. Its partner lights up on the other side.',{goal:'Find a shape whose own grid is a mirror image of itself.',done:mu===nu,win:'This shape equals its flipped partner, so its own grid is symmetrical.'})}
});

/* ---------- superspace ---------- */
lab('stair','Build a staircase','Tap a number to put it in J or take it out. Numbers in J stay level. The others go up.',194,u=>{
 const J=new Set(u.opt.J||[2,4]),n=5;const h=K=>{let a=0;return range(1,n).map(i=>K.has(i)?a:++a)};
 return()=>{const H=h(J);H.forEach((v,i)=>{const x=20+i*57;if(v)u.box(x,140-v*24,50,v*24,J.has(i+1)?'plum':'teal',{t:v,size:16});else u.text(x+25,130,'0','red',16);u.box(x,150,50,34,J.has(i+1)?'plum':'pale',{t:i+1,tap:()=>J.has(i+1)?J.delete(i+1):J.add(i+1),name:'Number '+(i+1)+(J.has(i+1)?', in J':', not in J')})});
  const p=H.reduce((a,b)=>a*b,1);let tot=0;for(let m=0;m<32;m++)tot+=h(new Set(range(1,5).filter(i=>m>>(i-1)&1))).reduce((a,b)=>a*b,1);
  u.say('Multiply the heights: '+H.join(' × ')+' = '+p+'.','Doing this for all 32 choices of J and adding gives '+tot+', the number of ways to put 5 people into ranked groups.',{goal:'Find a J whose product is exactly 24.',done:p===24})}
});
lab('ranked','Rank the groups','Tap a person to move them to the next place. Ties are allowed.',222,u=>{
 const S=[0,1,1,2],n=4;const got=new Set;
 return()=>{const used=[...new Set(S)].sort();const w=S.map(x=>used.indexOf(x));range(0,3).forEach(r=>{u.box(6,8+r*36,228,32,r<used.length?'pale':'#f3f6f9',{rx:8});u.text(22,24+r*36,['1st','2nd','3rd','4th'][r],r<used.length?'ink':'grey',12)});
  w.forEach((r,i)=>u.dot(70+i*44,24+r*36,15,['teal','plum','rust','blue'][i],{t:'ABCD'[i],name:'Person '+'ABCD'[i],tap:()=>S[i]=(S[i]+1)%4}));got.add(w.join(''));const c=range(1,n).map(k=>sum(M.supHilb(n,k)));c.forEach((v,i)=>{u.text(256,24+i*36,(i+1)+':','grey',12);u.text(286,24+i*36,v,i+1===used.length?'rust':'ink',15)});u.text(160,166,'Right-hand numbers: ways with 1, 2, 3 or 4 groups','grey',11);
  u.box(20,184,280,16,'pale');u.box(20,184,Math.max(6,280*got.size/75),16,'teal');u.text(160,212,'Found '+got.size+' of 75','ink',12);
  u.say(used.length+(used.length===1?' group':' groups')+'. In all, '+c.join(' + ')+' = 75 ways.','These are the ordered set partitions that the paper’s ring counts.',{goal:'Find 12 different arrangements.',done:got.size>=12,win:'You have found '+got.size+' so far. Can you plan a way to reach all 75?'})}
});
lab('hilbgrid','See the size of the ring','Pick n. Each number is the size of one piece of the ring.',210,u=>{
 let n=u.opt.n||4,s=null;u.slide('Variables n',2,5,n,v=>{n=v;s=null});
 return()=>{const R=range(0,n-1).map(d=>M.supHilb(n,n-d)),W=Math.max(...R.map(r=>r.length)),z=Math.min(40,280/W),mx=Math.max(...R.flat());R.forEach((r,d)=>{u.text(12,30+d*34,d,d===s?'rust':'plum',14);r.forEach((v,i)=>u.box(28+i*z,14+d*34,z-3,31,v>mx*.6?'teal':'mint',{t:v,size:Math.min(14,z*.5),rx:4,edge:d===s?'rust':null,tap:()=>s=d,name:'Row '+d+', column '+i+' is '+v}))});
  u.text(160,20+n*34+6,'how many ordinary letters →','grey',11);const t=sum(R.flat());u.say('The row number says how many sign-changing letters are used. The whole table adds to '+t+'.',s==null?'Tap a row to add it up.':'Row '+s+' adds to '+sum(R[s])+'. That is the number of ways to put '+n+' people into '+(n-s)+' ranked groups.',{goal:'Find the n whose table adds to 541.',done:t===541})}
});
lab('theta','Swap and change sign','Tap letters to build a product. θ letters change the sign when they swap.',150,u=>{
 let w=[['t',2],['x',1],['t',1]];const nm=([k,i])=>(k==='t'?'θ':'x')+sub(i);[['t',1],['t',2],['t',3],['x',1],['x',2]].forEach(a=>u.btn(nm(a),()=>{if(w.length<7)w.push(a)}));u.btn('Clear',()=>w=[]);u.btn('Undo',()=>w.pop());
 return()=>{w.forEach((a,i)=>u.box(14+i*42,18,38,42,a[0]==='t'?'plum':'teal',{t:nm(a),size:18}));if(!w.length)u.text(160,40,'Tap a letter below','grey');const t=w.filter(a=>a[0]==='t').map(a=>a[1]),x=w.filter(a=>a[0]==='x').map(a=>a[1]).sort(),k=M.inv(t),zero=new Set(t).size<t.length,ans=zero?'0':(k%2?'−':'')+[...x.map(i=>nm(['x',i])),...[...t].sort().map(i=>nm(['t',i]))].join(' ')||'1';
  u.text(160,86,'=','ink',18);u.text(160,120,ans,zero?'red':k%2?'rust':'teal',24);u.say(zero?'The same θ appears twice. Swapping the two copies changes the sign but not the product, so the product must be zero.':'Sorting the θ letters needs '+k+(k===1?' swap.':' swaps.')+(k%2?' An odd number leaves a minus sign.':' An even number leaves no minus sign.'),{goal:'Use all three θ letters and end with a plus sign, starting out of order.',done:!zero&&t.length===3&&k===2})}
});

/* ---------- arrows ---------- */
const qs={line:['A line',[[0,1],[1,2],[2,3]]],tri:['A triangle and a tail',[[0,1],[1,2],[2,0],[2,3]]],box:['A square',[[0,1],[1,2],[3,2],[0,3]]],star:['A star',[[0,1],[0,2],[0,3]]],kite:['A kite',[[0,1],[1,2],[0,2],[2,3],[1,3]]]};
const mat=e=>{const B=range(0,3).map(()=>[0,0,0,0]);e.forEach(([a,b])=>{B[a][b]++;B[b][a]--});return B};
const QP=[[70,40],[250,40],[250,170],[70,170]];
function drawQ(u,B,tap,o={}){for(let i=0;i<4;i++)for(let j=0;j<4;j++)if(B[i][j]>0&&!(o.gone?.has(i)||o.gone?.has(j))){const [a,b]=QP[i],[c,d]=QP[j],g=o.good?.some(([x,y])=>x===i&&y===j);u.arrow(a,b,c,d,g?'teal':o.good?'rust':'ink',3,22);if(B[i][j]>1){const mx=a+(c-a)*.36,my=b+(d-b)*.36;u.dot(mx,my,10,'gold',{t:B[i][j],size:12})}}
 QP.forEach(([x,y],i)=>{if(o.gone?.has(i))return;const inn=range(0,3).some(j=>B[j][i]>0),ou=range(0,3).some(j=>B[i][j]>0);u.dot(x,y,20,o.sel===i?'rust':inn&&ou?'ink':'teal',{t:'ABCD'[i],size:16,name:'Vertex '+'ABCD'[i],tap:()=>tap(i)})})}
lab('mutate','Mutate the arrows','Tap a circle. Paths through it make shortcuts, its own arrows turn round, and opposite arrows cancel.',206,u=>{
 let q=u.opt.q||'tri',B=mat(qs[q][1]),h=[];const re=()=>{B=mat(qs[q][1]);h=[]};u.pick('Start with',Object.entries(qs).map(([k,v])=>[k,v[0]]),q,v=>{q=v;re()});u.btn('Undo last',()=>{if(h.length){B=M.mutate(B,h.pop())}});u.btn('Start again',re);
 return()=>{drawQ(u,B,i=>{B=M.mutate(B,i);h.push(i)});const cyc=M.reach(B).some((r,i)=>r[i]);
  u.say('Taps so far: '+(h.map(i=>'ABCD'[i]).join(', ')||'none')+'. Tapping the same circle twice brings you back.',cyc?'There is a loop of arrows you can follow forever.':'No loops. Green circles are sources or sinks: their arrows all go out, or all come in.',{goal:q==='tri'?'Remove the loop.':'Make a loop of arrows.',done:q==='tri'?!cyc:cyc})}
});
lab('banff','Break it into pieces','Green arrows are covering pairs. Tap one end of a green arrow to remove it.',206,u=>{
 let q=u.opt.q||'kite',B,gone;const re=()=>{B=mat(qs[q][1]);gone=new Set};re();u.pick('Start with',Object.entries(qs).map(([k,v])=>[k,v[0]]),q,v=>{q=v;re()});u.btn('Start again',re);
 return()=>{const g=M.covering(B);drawQ(u,B,i=>{if(!g.some(p=>p.includes(i)))return;gone.add(i);B=B.map((r,a)=>r.map((x,b)=>a===i||b===i?0:x))},{good:g,gone});const left=B.flat().some(x=>x>0);
  u.say('A covering pair is an arrow that is not on any path running forever in both directions. '+(left?g.length+(g.length===1?' arrow is':' arrows are')+' green now.':''),!g.length&&left?'No green arrows. Every arrow lies on an endless path, so we would have to mutate first.':'The Banff test removes one end, and then the other end in a separate copy. Both leftovers must also pass.',{goal:'Remove circles until no arrows are left.',done:!left,win:'Only loose circles remain. Loose circles pass straight away.'})}
});
lab('triext','Join two pieces one way','Tap an arrow slot to turn it on or off. Every joining arrow must point from left to right.',196,u=>{
 const on=new Set(['0,0']),L=[[60,50],[60,140]],R=[[260,30],[260,95],[260,160]];
 return()=>{u.box(14,14,92,164,'#eaf6f3',{rx:14});u.box(214,8,92,176,'#f1edf9',{rx:14});u.arrow(...L[0],...L[1],'teal',3,18);u.arrow(...R[0],...R[1],'plum',3,18);u.arrow(...R[1],...R[2],'plum',3,18);
  L.forEach((a,i)=>R.forEach((b,j)=>{const k=i+','+j,o=on.has(k);if(o)u.arrow(...a,...b,'rust',2.5,18);else u.line(a[0]+18,a[1]+(b[1]-a[1])*.09,b[0]-18,b[1]-(b[1]-a[1])*.09,'pale',1.5,'4 5');const t=i?.36:.62;u.dot(a[0]+(b[0]-a[0])*t,a[1]+(b[1]-a[1])*t,8,o?'rust':'white',{edge:'rust',tap:()=>o?on.delete(k):on.add(k),name:'Joining arrow '+(i+1)+' to '+(j+1)})}));
  L.forEach((p,i)=>u.dot(...p,16,'teal',{t:'a'+sub(i+1)}));R.forEach((p,i)=>u.dot(...p,16,'plum',{t:'b'+sub(i+1)}));const cov=M.covering((()=>{const N=5,B=range(1,N).map(()=>Array(N).fill(0)),e=(a,b)=>{B[a][b]++;B[b][a]--};e(0,1);e(2,3);e(3,4);on.forEach(k=>{const [i,j]=k.split(',').map(Number);e(i,2+j)});return B})());
  u.say('Joining arrows: '+on.size+', all going the same way. Nothing can come back, so no new loop can appear.',cov.length+' arrows in the joined picture are covering pairs. That is '+(cov.length===3+on.size?'every one of them.':'not all of them.'),{goal:'Turn on all six joining arrows.',done:on.size===6})}
});

/* ---------- graphs ---------- */
const pal=['#d9e2ea','#006f68','#ae4325','#6545a7','#dfa400','#2563b8'];
lab('colour','Colour so neighbours differ','Tap a circle to change its colour. Joined circles need different colours.',196,u=>{
 let g=u.opt.g||'step',H=[3,3,4,5,5];const G={step:'Overlapping groups',path:'A path',ring:'A ring',claw:'A claw'},E=()=>g==='path'?[[0,1],[1,2],[2,3],[3,4]]:g==='ring'?[[0,1],[1,2],[2,3],[3,4],[0,4]]:g==='claw'?[[0,1],[0,2],[0,3],[0,4]]:[[0,1],[0,2],[1,2],[2,3],[3,4]],col=[1,0,0,0,0];u.pick('Shape',Object.entries(G),g,v=>{g=v;col.fill(0)});u.btn('Wipe',()=>col.fill(0));
 const P=i=>g==='claw'?i?[160+90*Math.cos(i*Math.PI/2+.8),95+72*Math.sin(i*Math.PI/2+.8)]:[160,95]:[160+88*Math.sin(2*Math.PI*i/5),100-80*Math.cos(2*Math.PI*i/5)];
 return()=>{const e=E();e.forEach(([a,b])=>{const bad=col[a]&&col[a]===col[b];u.line(...P(a),...P(b),bad?'red':'grey',bad?5:3)});col.forEach((c,i)=>u.dot(...P(i),18,pal[c],{t:i+1,tc:c?'white':'ink',tap:()=>col[i]=(c+1)%6,name:'Circle '+(i+1)}));const used=new Set(col.filter(x=>x)).size,ok=col.every(x=>x)&&!e.some(([a,b])=>col[a]===col[b]),cnt=[1,2,3,4].map(q=>M.colourings(5,e,q)),need=cnt.findIndex(x=>x>0)+1||5;
  u.say(cnt.map((c,i)=>(i+1)+(i?' colours: ':' colour: ')+c).join(', ')+' ways.',ok?'All neighbours differ, using '+used+' colours.':'A red line joins two circles of the same colour.',{goal:'Colour it properly with as few colours as possible.',done:ok&&used===need,win:need+' colours is the fewest possible here.'})}
});
lab('hess','Raise the steps, add the lines','Tap a column to raise its step. A green box in row i of column j joins i and j.',236,u=>{
 let h=(u.opt.h||[2,3,4,4]).slice();u.btn('All the way up',()=>h=[4,4,4,4]);u.btn('All the way down',()=>h=[1,2,3,4]);
 return()=>{const z=36,e=[];range(0,3).forEach(j=>range(0,3).forEach(i=>{const inn=i<h[j];if(inn&&i>j)e.push([j,i]);u.box(8+j*z,8+i*z,z-3,z-3,i===j?'ink':inn?i>j?'teal':'pale':'white',{t:i===j?i+1:'',edge:'pale',ew:1,tap:()=>{h[j]=h[j]>=4?j+1:h[j]+1;for(let k=j+1;k<4;k++)h[k]=Math.max(h[k],h[j]);for(let k=0;k<j;k++)h[k]=Math.min(h[k],h[j])},name:'Column '+(j+1)+' has height '+h[j]})}));
  const P=[[196,34],[292,34],[292,130],[196,130]];e.forEach(([a,b])=>u.line(...P[a],...P[b],'teal',3));P.forEach((p,i)=>u.dot(...p,15,'ink',{t:i+1}));
  // A shuffle fits when, for every j, the entry in column j sits no lower than height h(j).
  const fit=M.perms(4).filter(w=>w.every((v,j)=>v<=h[j]));u.bars([1,2,3,4].map(q=>M.colourings(4,e,q)),{y:216,h:52,labels:['1','2','3','4'],zero:1});
  u.say('Heights: '+h.join(', ')+'. '+fit.length+' of the 24 shuffles fit under the steps.','The bars count proper colourings of the picture using 1, 2, 3 or 4 colours.',{goal:'Find steps that allow exactly 2 shuffles.',done:fit.length===2})}
});
lab('indep','Choose with no neighbours','Tap circles to choose them. No line may join two chosen circles.',214,u=>{
 const G={path:['A path',[[0,1],[1,2],[2,3],[3,4]],[[30,60],[95,30],[160,60],[225,30],[290,60]]],ring:['A ring',[[0,1],[1,2],[2,3],[3,4],[4,0]],range(0,4).map(i=>[160+58*Math.sin(i*1.2566),64-54*Math.cos(i*1.2566)])],claw:['A claw',[[0,1],[0,2],[0,3]],[[160,56],[70,20],[250,20],[160,112]]],bull:['A bull',[[0,1],[1,2],[0,2],[0,3],[1,4]],[[120,70],[200,70],[160,112],[80,18],[240,18]]]};let g=u.opt.g||'claw',S=new Set;u.pick('Graph',Object.entries(G).map(([k,v])=>[k,v[0]]),g,v=>{g=v;S.clear()});
 return()=>{const [,e,P]=G[g],n=P.length,bad=e.some(([a,b])=>S.has(a)&&S.has(b)),c=M.stable(n,e),real=M.allReal(c),claw=M.clawIn(n,e);e.forEach(([a,b])=>u.line(...P[a],...P[b],S.has(a)&&S.has(b)?'red':'grey',S.has(a)&&S.has(b)?5:3));P.forEach((p,i)=>u.dot(...p,16,S.has(i)?'teal':'pale',{t:i+1,tap:()=>S.has(i)?S.delete(i):S.add(i),name:'Circle '+(i+1)}));
  u.bars(c,{y:192,h:46,labels:range(0,c.length-1),zero:1,colour:i=>i===S.size&&!bad?'rust':'teal'});u.say(bad?'Two chosen circles are joined. Remove one.':'You chose '+S.size+'. Allowed choices of that size: '+(c[S.size]||0)+'.','Polynomial: '+c.map((v,i)=>i?(v===1?'':v)+'x'+(i>1?sup(i):''):v).join(' + ')+'. '+(real?'All its zeros are real.':'Some of its zeros are complex.'),claw?'This graph contains a claw, so the theorem makes no promise.':'No claw here, so the theorem promises real zeros.',{goal:'Choose the largest set you can.',done:!bad&&S.size===c.length-1})}
});
lab('forest','Pick lines, avoid loops','Tap a line to choose it. A choice counts only if it makes no loop.',220,u=>{
 const P=[[60,24],[200,24],[200,124],[60,124]],E=[[0,1],[1,2],[2,3],[3,0],[0,2],[1,3]],S=new Set([0,1]);const acyc=s=>{const r=[0,1,2,3],f=x=>r[x]===x?x:f(r[x]);for(const i of s){const a=f(E[i][0]),b=f(E[i][1]);if(a===b)return false;r[a]=b}return true};
 return()=>{const ok=acyc(S);E.forEach(([a,b],i)=>{const [x,y]=P[a],[s,t]=P[b],f=i===4?.3:i===5?.3:.5;u.line(x,y,s,t,S.has(i)?ok?'teal':'red':'pale',S.has(i)?6:4);u.dot(x+(s-x)*f,y+(t-y)*f,10,S.has(i)?ok?'teal':'red':'white',{edge:'grey',ew:1.5,tap:()=>S.has(i)?S.delete(i):S.add(i),name:'Line '+(i+1)})});P.forEach(p=>u.dot(...p,8,'ink'));
  const c=[0,0,0,0];for(let m=0;m<64;m++){const s=E.map((_,i)=>i).filter(i=>m>>i&1);if(s.length<4&&acyc(s))c[s.length]++}u.bars(c,{y:198,h:44,labels:[0,1,2,3],zero:1,colour:i=>ok&&i===S.size?'rust':'teal'});
  u.say(ok?'No loop: these '+S.size+' lines are independent.':'These lines contain a loop, so they are not independent.','Independent choices of 0, 1, 2 and 3 lines: '+c.join(', ')+'. Check: '+c[1]+'² ≥ '+c[0]+'×'+c[2]+' and '+c[2]+'² ≥ '+c[1]+'×'+c[3]+'.',{goal:'Connect all four dots with no loop.',done:ok&&S.size===3,win:'That is a spanning tree. There are '+c[3]+' of them.'})}
});

/* ---------- square tables ---------- */
const S3=[[1,2,3],[2,3,1],[3,1,2],[1,3,2],[2,1,3],[3,2,1]];
lab('products','Six paths through a table','Tap a number to raise it. Tap a picture to see one way of choosing a square from every row and column.',246,u=>{
 let A=(u.opt.A||[[3,2,1],[2,2,1],[1,1,1]]).map(r=>[...r]),s=0,k=u.opt.k||'det';const ch={det:['Determinant',[1,1,1,-1,-1,-1]],per:['Permanent',[1,1,1,1,1,1]],hook:['Hook (2, 1) immanant',[2,-1,-1,0,0,0]]};u.pick('Weights',Object.entries(ch).map(([a,b])=>[a,b[0]]),k,v=>k=v);
 return()=>{const w=S3[s],W=ch[k][1],P=S3.map(w=>A[0][w[0]-1]*A[1][w[1]-1]*A[2][w[2]-1]);A.forEach((R,r)=>R.forEach((v,c)=>u.box(8+c*44,6+r*44,40,40,w[r]===c+1?'plum':'mint',{t:v+'',size:18,tap:()=>A[r][c]=(A[r][c]+1)%8,name:'Row '+(r+1)+', column '+(c+1)+' is '+v})));
  u.text(230,30,A.map((R,r)=>R[w[r]-1]).join(' × '),'plum',18);u.text(230,60,'= '+P[s],'ink',20);u.text(230,92,'weight '+signed(W[s]),W[s]<0?'red':'ink',15);u.text(230,120,'adds '+signed(W[s]*P[s]),W[s]*P[s]<0?'red':'teal',16);
  S3.forEach((q,i)=>{const x=6+i*52;u.box(x,150,48,66,i===s?'gold':'pale',{tap:()=>s=i,name:'Choice '+q.join(' ')});q.forEach((c,r)=>range(0,2).forEach(d=>{const n=u.node('rect',{x:x+6+d*12,y:155+r*12,width:10,height:10,rx:2,fill:d===c-1?C.plum:C.white});n.style.pointerEvents='none'}));u.text(x+24,206,signed(W[i])+'×'+P[i],W[i]<0?'red':'ink',11).style.pointerEvents='none'});
  const T=sum(P.map((x,i)=>x*W[i]));u.text(160,234,ch[k][0]+' = '+signed(T),T<0?'red':'teal',16);
  u.say({det:'The determinant gives +1 to three choices and −1 to the other three.',per:'The permanent adds every choice. Nothing is taken away.',hook:'This immanant gives 2 to the straight choice, −1 to the two loops of three, and 0 to the swaps.'}[k],{goal:'Change the table so the '+(k==='per'?'permanent is exactly 30.':'total is zero, with no zeros in the table.'),done:k==='per'?T===30:T===0&&A.flat().every(x=>x)})}
});
lab('network','Count roads, make a table','Tap a road to open or close it. All traffic goes from left to right.',250,u=>{
 // Vertical links between three horizontal roads, all running left to right.
 const links=[[0,1,0],[1,2,1],[1,0,2],[2,1,3],[0,1,4],[1,2,5]],on=new Set([0,2,3]);let pick=null;const X=k=>58+k*36,Y=r=>28+r*46;
 return()=>{const T=[0,1,2].map(a=>{const v=[0,0,0];v[a]=1;links.forEach(([x,y],k)=>{if(on.has(k))v[y]+=v[x]});return v});range(0,2).forEach(r=>{u.arrow(30,Y(r),290,Y(r),'grey',3);u.dot(18,Y(r),12,'teal',{t:r+1,size:12});u.dot(303,Y(r),12,'plum',{t:r+1,size:12})});
  links.forEach(([a,b],k)=>{const o=on.has(k),d=b>a?1:-1;if(o)u.arrow(X(k),Y(a),X(k)+24,Y(b)-d*3,'rust',4);else u.line(X(k),Y(a),X(k)+24,Y(b),'pale',3,'5 6');u.dot(X(k)+12,(Y(a)+Y(b))/2,7,o?'rust':'white',{edge:'rust',ew:2,tap:()=>o?on.delete(k):on.add(k),name:'Road '+(k+1)})});
  T.forEach((r,i)=>r.forEach((v,j)=>u.box(24+j*36,148+i*32,33,29,pick&&pick[0].includes(i)&&pick[1].includes(j)?'gold':'mint',{t:v+'',size:15})));
  const two=[[0,1],[0,2],[1,2]],mn=[];two.forEach(r=>two.forEach(c=>mn.push([r,c,T[r[0]][c[0]]*T[r[1]][c[1]]-T[r[0]][c[1]]*T[r[1]][c[0]]])));mn.forEach(([r,c,v],i)=>{const hot=pick&&pick[0]===r&&pick[1]===c;u.box(166+i%3*46,148+Math.floor(i/3)*32,43,29,hot?'gold':'pale',{t:v+'',size:15,tap:()=>pick=hot?null:[r,c],name:'Two by two minor is '+v})});
  u.text(76,138,'ways from row to column','ink',11);u.text(236,138,'all 2×2 determinants','ink',11);const det=sum(S3.map((w,i)=>(i<3?1:-1)*T[0][w[0]-1]*T[1][w[1]-1]*T[2][w[2]-1]));
  u.say('Left table: how many routes join each start to each finish.','Right table: each 2×2 determinant counts pairs of routes that never touch. None can be negative! The full 3×3 determinant is '+det+'.',{goal:'Get a 3 somewhere in the left table.',done:T.flat().some(x=>x>=3)})}
});

/* ---------- shapes made of triangles ---------- */
lab('triangles','Glue triangles together','Tap a triangle to add it or take it away. Corners and edges are counted for you.',226,u=>{
 const S=new Set([0,1,2]),P=[[110,100],...range(0,5).map(i=>[110+92*Math.sin(i*Math.PI/3),100-92*Math.cos(i*Math.PI/3)])],T=range(0,5).map(i=>[0,1+i,1+(i+1)%6]);
 return()=>{const V=new Set,E=new Map;T.forEach((t,i)=>{const on=S.has(i);const n=u.path('M'+t.map(k=>P[k].map(x=>x.toFixed(1)).join(' ')).join('L')+'Z',on?'white':'pale',3,on?['teal','plum','blue','rust','ink','#a37300'][i]:'#f3f6f9');n.setAttribute('class','tap');n.setAttribute('role','button');n.setAttribute('tabindex','0');n.setAttribute('aria-label','Triangle '+(i+1)+(on?', on':', off'));const go=()=>on?S.delete(i):S.add(i);n.addEventListener('click',()=>{go();u.again()});n.addEventListener('keydown',e=>{if(e.key==='Enter'||e.key===' '){e.preventDefault();go();u.again()}});if(on){t.forEach(k=>V.add(k));[[0,1],[0,2],[1,2]].forEach(([a,b])=>{const k=[t[a],t[b]].sort().join();E.set(k,(E.get(k)||0)+1)})}});
  V.forEach(k=>u.dot(...P[k],6,'gold',{edge:'ink',ew:1.5}));const f=[1,V.size,E.size,S.size],h=M.hFromF(f),eu=V.size-E.size+S.size,rim=[...E.values()].filter(x=>x===1).length;
  ['Corners','Edges','Triangles'].forEach((t,i)=>{u.text(266,18+i*46,t,'grey',12);u.text(266,38+i*46,f[i+1],['rust','plum','teal'][i],20)});u.text(266,156,'h-list','grey',12);u.text(266,176,h.map(signed).join(', '),h.some(x=>x<0)?'red':'ink',14);
  u.say('Corners − edges + triangles = '+V.size+' − '+E.size+' + '+S.size+' = '+eu+'. Edges on the rim: '+rim+'.','The h-list is the same information, rearranged. Its numbers add up to the number of triangles.',{goal:'Get a negative number in the h-list.',done:h.some(x=>x<0),win:'The triangles meet only at a corner. That is not a well-joined shape, and the h-list notices.'})}
});
const phi=(1+Math.sqrt(5))/2;
const solids={tet:['Tetrahedron',[[1,1,1],[1,-1,-1],[-1,1,-1],[-1,-1,1]]],oct:['Octahedron',[[1.5,0,0],[-1.5,0,0],[0,1.5,0],[0,-1.5,0],[0,0,1.5],[0,0,-1.5]]],ico:['Icosahedron',[[0,1,phi],[0,1,-phi],[0,-1,phi],[0,-1,-phi],[1,phi,0],[1,-phi,0],[-1,phi,0],[-1,-phi,0],[phi,0,1],[phi,0,-1],[-phi,0,1],[-phi,0,-1]].map(v=>v.map(x=>x*.85))],bip:['Double pyramid',[[0,0,1.7],[0,0,-1.7],...range(0,2).map(i=>[1.5*Math.cos(i*2.0944),1.5*Math.sin(i*2.0944),0])]],cube:['Cube',[-1,1].flatMap(a=>[-1,1].flatMap(b=>[-1,1].map(c=>[a,b,c])))],pyr:['Square pyramid',[[1,1,-.8],[1,-1,-.8],[-1,-1,-.8],[-1,1,-.8],[0,0,1.2]]],pri:['Triangular prism',[-1,1].flatMap(z=>range(0,2).map(i=>[1.3*Math.cos(i*2.0944),1.3*Math.sin(i*2.0944),z]))]};
// Faces found from the points: a plane through three of them with the rest on one side.
M.hull=V=>{const F=new Map,n=V.length,d=(a,b)=>a[0]*b[0]+a[1]*b[1]+a[2]*b[2],m=(a,b)=>a.map((x,i)=>x-b[i]),x=(a,b)=>[a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0]];for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)for(let k=j+1;k<n;k++){let N=x(m(V[j],V[i]),m(V[k],V[i]));const s=V.map(v=>d(N,m(v,V[i])));if(s.some(t=>t>1e-6)&&s.some(t=>t<-1e-6))continue;if(s.some(t=>t>1e-6))N=N.map(t=>-t);const on=range(0,n-1).filter(t=>Math.abs(s[t])<1e-6);if(F.has(on.join()))continue;const c=[0,1,2].map(a=>sum(on.map(t=>V[t][a]))/on.length),e1=m(V[on[0]],c),e2=x(N,e1),l1=Math.sqrt(d(e1,e1)),l2=Math.sqrt(d(e2,e2));on.sort((a,b)=>Math.atan2(d(m(V[a],c),e2)/l2,d(m(V[a],c),e1)/l1)-Math.atan2(d(m(V[b],c),e2)/l2,d(m(V[b],c),e1)/l1));F.set([...on].sort((a,b)=>a-b).join(),{on,N})}return [...F.values()]};
lab('solid','Turn a solid and count','Drag the slider to turn the shape. Pick another one to compare the counts.',232,u=>{
 const show=u.opt.show||'h',tri=['tet','bip','oct','ico'],keys=show==='cd'?Object.keys(solids):tri;let k=u.opt.k||'oct',a=25;u.pick('Solid',keys.map(x=>[x,solids[x][0]]),k,v=>k=v);u.slide('Turn',0,360,a,v=>a=v);
 return()=>{const V=solids[k][1],F=M.hull(V),r=a*Math.PI/180,rot=([x,y,z])=>{const X=x*Math.cos(r)-y*Math.sin(r),Y=x*Math.sin(r)+y*Math.cos(r);return [X,Y*.35+z*.94,Y*.94-z*.35]},Q=V.map(rot),pt=q=>[100+q[0]*48,104-q[1]*48];
  F.map(f=>({f,n:rot(f.N)})).sort((p,q)=>p.n[2]<q.n[2]?1:-1).forEach(({f,n})=>{const front=n[2]<0,l=Math.hypot(...n),sh=Math.max(0,Math.min(1,.35-.65*n[2]/l+.2*n[1]/l));u.path('M'+f.on.map(i=>pt(Q[i]).map(t=>t.toFixed(1)).join(' ')).join('L')+'Z',front?'ink':'grey',front?2:1,front?'rgb('+[215-sh*150,238-sh*70,234-sh*70].map(Math.round).join()+')':'none')});
  const f=[1,V.length,V.length+F.length-2,F.length];['Corners','Edges','Faces'].forEach((t,i)=>{u.text(262,18+i*44,t,'grey',12);u.text(262,38+i*44,f[i+1],['rust','plum','teal'][i],20)});
  if(show==='cd'){u.text(262,154,'cd-index','grey',12);u.text(262,176,'c³ + '+(f[1]-2)+' dc + '+(f[3]-2)+' cd','ink',13);u.say('Corners − edges + faces = '+(f[1]-f[2]+f[3])+' every time.','For a solid, the cd-index packs all the face counts into two numbers: corners − 2 = '+(f[1]-2)+' and faces − 2 = '+(f[3]-2)+'. Neither can be negative.',{goal:'Find a solid whose two numbers are equal but are not both 2.',done:f[1]===f[3]&&f[1]!==4})}
  else{const h=M.hFromF(f),g=M.gamma(h),edges=new Set(F.flatMap(x=>x.on.map((p,i)=>[p,x.on[(i+1)%x.on.length]].sort((a,b)=>a-b).join()))),faces=new Set(F.map(x=>[...x.on].sort((a,b)=>a-b).join()));let empty=false;for(let p=0;p<V.length;p++)for(let q=p+1;q<V.length;q++)for(let s=q+1;s<V.length;s++)if([[p,q],[p,s],[q,s]].every(e=>edges.has(e.join()))&&!faces.has([p,q,s].join()))empty=true;if(k==='tet')empty=true;
   u.text(262,150,'h-list','grey',12);u.text(262,170,h.join(', '),'ink',15);if(show==='gamma'){u.text(262,196,'gamma','grey',12);u.text(262,216,g.map(signed).join(', '),g.some(x=>x<0)?'red':'teal',15)}else{u.text(262,196,'g-list','grey',12);u.text(262,216,'1, '+(h[1]-1),'teal',15)}
   if(show==='gamma')u.say(k==='tet'?'Every corner is joined to every other, but the inside is not filled. So this is not a flag shape.':empty?'Some ring of three edges is not a face, so this is not a flag shape.':'Every ring of three edges is a face. This is a flag shape.',g.some(x=>x<0)?'The gamma list has a negative number. That is allowed, because the rule is only for flag shapes.':'The gamma list has no negatives.',{goal:'Find the flag shape with the biggest gamma number.',done:k==='ico'});
   else u.say('The h-list '+h.join(', ')+' reads the same backwards, and it climbs to the middle.','The g-list records each step up. The g-theorem says these steps can never go down.',{goal:'Find the solid whose h-list climbs the highest.',done:k==='ico'})}}
});
lab('own','Give every face one owner','Each triangle owns a block of faces. Pick the smallest face in each block, so every face has exactly one owner.',222,u=>{
 const F={big:['ABC','BCD','CDE']},sub3=f=>{const o=[];for(let m=0;m<8;m++)o.push([...f].filter((_,i)=>m>>i&1).join(''));return o.sort((a,b)=>a.length-b.length||(a<b?-1:1))},low={ABC:'',BCD:'B',CDE:'CD'},all=[...new Set(F.big.flatMap(sub3))].sort((a,b)=>a.length-b.length||(a<b?-1:1)),nm=x=>x||'∅',col={ABC:'teal',BCD:'plum',CDE:'rust'};
 F.big.forEach(f=>u.pick(f+' starts at',sub3(f).map(x=>[x,nm(x)]),low[f],v=>low[f]=v));
 return()=>{const P={A:[24,64],B:[70,16],C:[104,72],D:[158,22],E:[186,82]};F.big.forEach(f=>u.path('M'+[...f].map(v=>P[v].join(' ')).join('L')+'Z','white',3,col[f]));Object.entries(P).forEach(([v,p])=>u.dot(...p,10,'ink',{t:v,size:12}));
  let good=true;const rows=[0,1,2,3].map(s=>all.filter(x=>x.length===s));rows.forEach((R,r)=>R.forEach((x,i)=>{const ow=F.big.filter(f=>[...x].every(c=>f.includes(c))&&[...low[f]].every(c=>x.includes(c)));if(ow.length!==1)good=false;const w=R.length>5?44:44,X=160-R.length*w/2+i*w;u.box(X+1,104+r*29,w-4,25,ow.length===1?col[ow[0]]:ow.length?'red':'pale',{t:nm(x)+(ow.length>1?' ×'+ow.length:''),size:12})}));
  u.say('Coloured faces have one owner. Red faces have more than one. Pale faces have none.',{goal:'Colour all '+all.length+' faces with no red and no pale.',done:good,win:'A perfect partition! Stanley asked whether every Cohen–Macaulay shape has one. The answer turned out to be no.'})}
});
lab('kfold','Split into bigger blocks','Use the buttons to choose which directions every block uses. A block with k directions holds 2 × 2 × … faces.',210,u=>{
 let D=new Set([0]);const X=m=>[160+((m&1?1:0)-(m&4?1:0))*80,186-((m&1?1:0)+(m&2?1:0)+(m&4?1:0))*54],nm=m=>m?'ABC'.split('').filter((_,i)=>m>>i&1).join(''):'∅';[0,1,2].forEach(i=>u.btn('Use '+'ABC'[i],b=>{D.has(i)?D.delete(i):D.add(i);b.setAttribute('aria-pressed',D.has(i))}).setAttribute('aria-pressed',D.has(i)));
 return()=>{const mask=sum([...D].map(i=>1<<i)),cols=['teal','plum','rust','blue','ink','grey','#a37300','#7a1f5c'],bot=[...new Set(range(0,7).map(m=>m&~mask))];for(let m=0;m<8;m++)for(let i=0;i<3;i++)if(!(m>>i&1)){const [a,b]=X(m),[c,d]=X(m|1<<i);u.line(a,b,c,d,D.has(i)?cols[bot.indexOf(m&~mask)]:'pale',D.has(i)?5:2)}for(let m=0;m<8;m++)u.dot(...X(m),17,cols[bot.indexOf(m&~mask)],{t:nm(m),size:12});
  u.say('The 8 faces of a solid triangle split into '+bot.length+(bot.length===1?' block':' blocks')+' of '+8/bot.length+'.','A block with k directions is a Boolean interval of rank k.',{goal:'Split the 8 faces into 2 blocks of 4.',done:bot.length===2})}
});
lab('light','Turn the light','Move the slider to turn the stick. Its shadow on the floor changes length.',190,u=>{let a=40;u.slide('Angle',0,90,a,v=>a=v);return()=>{const r=a*Math.PI/180,x=70+170*Math.cos(r),y=156-140*Math.sin(r);u.line(20,158,300,158,'grey',4);u.line(70,156,x,y,'plum',7);u.line(x,y,x,156,'gold',2.5,'5 6');u.line(70,162,x,162,'rust',7);u.dot(x,y,7,'plum');u.text(150,180,'shadow','rust',13);u.say('Angle '+a+'°. Shadow ÷ stick = cos '+a+'° = '+Math.cos(r).toFixed(3)+'.','The shadow is never longer than the stick.',{goal:'Make the shadow exactly half as long as the stick.',done:a===60,win:'At 60° the cosine is exactly one half.'})}});

/* ---------- points, lines and colours ---------- */
lab('flats','Close up a set of points','Tap points. The set grows until it includes every line through two of your points.',228,u=>{
 const G={fano:['Seven points, seven lines',[[110,14],[18,172],[202,172],[64,93],[156,93],[110,172],[110,119]],[[0,3,1],[0,4,2],[1,5,2],[0,6,5],[1,6,4],[2,6,3],[3,4,5]]],k4:['Six points, four long lines',[[110,14],[18,172],[202,172],[64,93],[156,93],[110,120]],[[0,3,1],[0,4,2],[1,5,4],[2,5,3]]],pen:['Five points, one long line',[[20,150],[80,150],[140,150],[200,150],[110,30]],[[0,1,2,3]]],five:['Five points, no long lines',[[110,18],[20,82],[54,176],[166,176],[200,82]],[]]};let g=u.opt.g||'k4',S=new Set([0,3]);u.pick('Points',Object.entries(G).map(([k,v])=>[k,v[0]]),g,v=>{g=v;S=new Set});u.btn('Clear',()=>S.clear());
 return()=>{const [,P,L]=G[g],n=P.length,lines=[...L];for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)if(!lines.some(l=>l.includes(i)&&l.includes(j)))lines.push([i,j]);const s=[...S],W=[1,n,lines.length,1];let cl,rk;if(s.length<2){cl=s;rk=s.length}else{const l=lines.find(l=>s.every(x=>l.includes(x)));cl=l||range(0,n-1);rk=l?2:3}
  lines.forEach(l=>{const hot=rk===2&&l===lines.find(m=>s.every(x=>m.includes(x)));if(g==='fano'&&l.join()==='3,4,5')u.node('circle',{cx:110,cy:119,r:53,fill:'none',stroke:hot?C.teal:C.pale,'stroke-width':hot?6:3});else{const a=P[l[0]],b=P[l.at(-1)];const q=l.map(i=>P[i]).sort((x,y)=>x[0]-y[0]||x[1]-y[1]);u.line(...q[0],...q.at(-1),hot?'teal':'pale',hot?6:3)}});P.forEach((p,i)=>u.dot(...p,14,S.has(i)?'rust':cl.includes(i)?'gold':'ink',{t:i+1,size:12,tap:()=>S.has(i)?S.delete(i):S.add(i),name:'Point '+(i+1)}));
  u.bars(W,{x:226,w:90,y:150,h:100,labels:['0','1','2','3'],zero:1,colour:i=>i===rk?'rust':'teal'});u.text(270,182,'rank','grey',11);u.text(270,20,'closed sets','grey',11);
  u.say('Your points close up to '+cl.length+(cl.length===1?' point':' points')+', of rank '+rk+'.','Closed sets by rank: '+W.join(', ')+'. There are always at least as many lines as points.',{goal:'Find a point set with exactly as many lines as points.',done:n===lines.length,win:n+' points and '+n+' lines. De Bruijn and Erdős proved you can never have fewer lines.'})}
});
lab('aps','Dodge equal steps','Tap a number to change its colour. Avoid three equally spaced numbers of one colour.',150,u=>{
 let n=8;const c=Array(9).fill(0).map((_,i)=>i%2);u.slide('How many numbers',5,9,n,v=>n=v);u.btn('Swap all colours',()=>c.forEach((x,i)=>c[i]=1-x));
 return()=>{const bad=[];for(let a=0;a<n;a++)for(let d=1;a+2*d<n;d++)if(c[a]===c[a+d]&&c[a]===c[a+2*d])bad.push([a,a+d,a+2*d]);const s=300/n,X=i=>10+s*i+s/2;bad.forEach((b,k)=>u.path('M'+X(b[0])+' 92Q'+X(b[1])+' '+(66-k%6*11)+' '+X(b[2])+' 92','red',2));range(0,n-1).forEach(i=>u.dot(X(i),112,15,c[i]?'rust':'teal',{t:i+1,name:'Number '+(i+1),tap:()=>c[i]=1-c[i]}));
  u.say(bad.length?bad.length+(bad.length===1?' equal-step trio':' equal-step trios')+' of one colour. One is '+bad[0].map(x=>x+1).join(', ')+'.':'No equal-step trio of one colour!',n===9?'With 9 numbers there are 512 colourings, and every one of them has a trio.':'With '+n+' numbers it can be done.',{goal:'Colour 1 to 8 with no trio.',done:n===8&&!bad.length,win:'You did it! At 9 it becomes impossible, so the two-colour van der Waerden number for three terms is 9.'})}
});
lab('squares','Colour by remainders','Pick a prime. Green numbers are square remainders and orange ones are not.',178,u=>{
 let p=u.opt.p||11;u.pick('Prime',[5,7,11,13,17,19,23,29,31,37].map(x=>[x,x]),p,v=>p=+v);
 return()=>{const N=p-1,k=Math.min(9,Math.ceil(Math.sqrt(N*1.9))),z=Math.min(54,300/k,150/Math.ceil(N/k)),L=range(1,N).map(x=>M.legendre(x,p));let best=[];for(let a=1;a<=N;a++)for(let d=1;d<=N;d++){const r=[a];while(r.at(-1)+d<=N&&L[r.at(-1)+d-1]===L[a-1])r.push(r.at(-1)+d);if(r.length>best.length)best=r}
  L.forEach((v,i)=>u.box(160-k*z/2+i%k*z,8+Math.floor(i/k)*z,z-4,z-4,v>0?'teal':'rust',{t:i+1,size:z*.38,edge:best.includes(i+1)?'gold':null,ew:4}));
  u.say('A number is green when some square leaves it as a remainder on dividing by '+p+'.','The longest equal-step run of one colour has '+best.length+' terms: '+best.join(', ')+' (gold edges).',{goal:'What is the first prime here with a run of 4?',done:p===13})}
});

/* ---------- symmetry ---------- */
lab('orbits','Sort the products into families','Each card is a product of letters. Shuffling the letters moves cards around inside a family.',226,u=>{
 let n=3,d=u.opt.d||3,s=null;u.slide('Letters',2,4,n,v=>{n=v;s=null});u.slide('Letters in each product',1,4,d,v=>{d=v;s=null});
 return()=>{const out=[];const go=(a,i,l)=>{if(i===n-1){out.push([...a,l]);return}for(let e=l;e>=0;e--)go([...a,e],i+1,l-e)};go([],0,d);const ty=e=>[...e].sort((a,b)=>b-a).filter(x=>x).join(' + '),T=[...new Set(out.map(ty))],nm=e=>e.map((x,i)=>x?'abcd'[i]+(x>1?sup(x):''):'').join(''),k=7,z=44,h=Math.min(38,210/Math.ceil(out.length/k)),cols=['teal','plum','rust','blue','ink'];
  out.sort((a,b)=>T.indexOf(ty(a))-T.indexOf(ty(b)));out.forEach((e,i)=>{const t=T.indexOf(ty(e));u.box(6+i%k*z,6+Math.floor(i/k)*h,z-4,h-4,s==null||s===t?cols[t]:'pale',{t:nm(e),size:12,tap:()=>s=s===t?null:t,name:nm(e)})});
  u.say(out.length+' products in '+T.length+(T.length===1?' family.':' families.')+(s!=null?' This family has type '+T[s]+'.':' Tap a card to light up its family.'),'The number of families is a restriction coefficient. It says how many copies of the “nothing moves” type appear.',{goal:'Find settings that give exactly 5 families.',done:T.length===5,win:'The families match the partitions of 4: there are exactly five.'})}
});
lab('choose','Split the choices in two','Tap letters to choose k of them. Then see how the choices split when one letter stops moving.',214,u=>{
 let n=5,k=u.opt.k||2;const S=new Set([0,4]);u.slide('Choose',1,4,k,v=>{k=v});
 return()=>{while(S.size>k)S.delete([...S][0]);range(0,4).forEach(i=>u.dot(52+i*54,24,18,S.has(i)?'teal':i===4?'gold':'pale',{t:'abcde'[i],size:16,name:'Letter '+'abcde'[i],tap:()=>S.has(i)?S.delete(i):S.add(i)}));const all=[];for(let m=0;m<32;m++){const c=range(0,4).filter(i=>m>>i&1);if(c.length===k)all.push(c)}const A=all.filter(c=>c.includes(4)),B=all.filter(c=>!c.includes(4)),cur=[...S].sort().join();
  [[A,8,'with e: '+A.length,'rust'],[B,166,'without e: '+B.length,'plum']].forEach(([L,x,t,c])=>{u.text(x+73,62,t,c,14);L.forEach((q,i)=>u.box(x+i%3*49,78+Math.floor(i/3)*30,46,26,q.join()===cur?'gold':c,{t:q.map(j=>'abcde'[j]).join(''),size:12}))});
  u.say(all.length+' choices = '+A.length+' with e + '+B.length+' without e.','The full set of choices is one type for the big symmetry group. For shuffles of the letters it splits into two hook shapes, of these same two sizes.',{goal:'Find the k that puts 6 choices with e and 4 without.',done:A.length===6&&B.length===4})}
});
window.LABS=LAB;window.LabMath=M;window.mountLab=mount;
})();
