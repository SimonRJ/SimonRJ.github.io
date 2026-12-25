// Checks for the page on Latin squares: node research/tools/originals/checks/other-07.js
// It runs the calculating part of the page's own pictures file and tests the statements and examples in the notes.
const fs=require('fs'),path=require('path');global.window={};const nul=()=>{};new Function('window','W',fs.readFileSync(path.join(__dirname,'../../../../assets/papers/other-07-viz.js'),'utf8'))(window,{widget:nul,clip:nul,scene:nul,steps:nul,lesson:nul});
const S=window.OTHER07,{SQ,best,countFull,isLatin,clock,blow,SMALL,mod,span,sum}=S;let ok=0,bad=0;const T=(c,m)=>{c?ok++:(bad++,bad<20&&console.log('BAD',m))};
const good=(L,p)=>{const c=p.map((j,i)=>[i,j]).filter(x=>x[1]>=0);return new Set(c.map(x=>x[1])).size===c.length&&new Set(c.map(([i,j])=>L[i][j])).size===c.length};
for(const [k,[,L]] of Object.entries(SQ)){T(isLatin(L),k);const p=best(L);T(good(L,p),k);T(p.filter(x=>x>=0).length===L.length-(countFull(L)?0:1),k)}
T([1,3,5,7,9].map(n=>countFull(clock(n))).join()==='1,3,15,133,2025','odd clocks');T([2,4,6,8].every(n=>!countFull(clock(n))),'even clocks');
// all small squares with first row and column in order
const reduced=(n,cb)=>{const L=span(n).map(i=>span(n).map(j=>i?(j?-1:i):j)),c=span(n).map(j=>1<<j),r=span(n).map(i=>1<<i);const go=(i,j)=>{if(i===n)return cb(L);if(j===n)return go(i+1,1);for(let v=0;v<n;v++){const b=1<<v;if(r[i]&b||c[j]&b)continue;L[i][j]=v;r[i]|=b;c[j]|=b;go(i,j+1);r[i]&=~b;c[j]&=~b}};go(1,1)};
const has=(L,k)=>{const n=L.length;const go=(i,c,s,k)=>{if(i===n)return true;for(let j=0;j<n;j++)if(!(c>>j&1)&&!(s>>L[i][j]&1)&&go(i+1,c|1<<j,s|1<<L[i][j],k))return true;return k>0&&go(i+1,c,s,k-1)};return go(0,0,0,k)};
for(const [n,a,b] of SMALL){let t=0,no=0;reduced(n,L=>{t++;if(!has(L,0)){no++;if(!has(L,1))bad++}});T(t===a&&no===b,'small '+n+' '+t+' '+no)}
// blown-up clocks
for(const m of [3,5]){const L=blow(2,m,1);T(isLatin(L)&&!has(L,0)&&has(L,1),'blow 2 '+m)}T(isLatin(blow(3,3,1)),'blow 3');
// closing rule, and the hidden clock
for(const n of [5,7,8])for(let c=0;c<n;c++)for(let d=0;d<n;d++)for(let e=0;e<n;e++)for(let x=0;x<n;x++)T(S.walkIn(clock(n),[c,d,e],x).close===mod(c-d+e,n),'closing');
for(let x0=0;x0<5;x0++)for(let y0=0;y0<5;y0++){const L=S.SCR,z=L[x0][y0],f=S.adder(L,z);for(let a=0;a<5;a++){T(f(a,z)===a&&f(z,a)===a,'zero');T(span(5).some(b=>f(a,b)===z),'opposite');for(let b=0;b<5;b++){T(f(a,b)===f(b,a),'order');T(f(L[a][y0],L[x0][b])===L[a][b],'names');for(let c=0;c<5;c++)T(f(f(a,b),c)===f(a,f(b,c)),'brackets')}}}
// colour switches in the mixed square
for(const [k,[cs,u,v]] of Object.entries(S.SWM.ex)){const L=S.MIX,p1=[[u.z,u.y],[u.x,u.w],[v.x,v.y],[v.z,v.w]],p2=[[u.x,u.y],[u.z,u.w],[v.z,v.y],[v.x,v.w]],f=p=>[p.map(q=>q[0]).sort().join(),p.map(q=>q[1]).sort().join()].join('|'),col=p=>p.map(q=>L[q[0]][q[1]]).sort();T(f(p1)===f(p2)&&new Set(p1.map(q=>q[0])).size===4,'switch '+k);T(col(p1).join()===[...cs,u.close].sort().join()&&col(p2).join()===[...cs,v.close].sort().join(),'colours '+k)}
T(S.SWM.M[0][1]===86,'86 switches');
// Lemma 12: the count of good bridges, and the overlap bound
for(const n of [12,20,31,40])for(const [x,y] of [[0,3],[1,1],[2,n-2],[5,0]]){let g=0;for(let a=0;a<n;a++)for(let e=0;e<n;e++)g+=S.goodBridge(n,x,y,a,e);T(g>=n*n-8*n,'bridges '+n+' '+g);if(n===12&&x===0&&y===3)T(g===68,'68')}
for(let n=112;n<400;n++)T((n*n-8*n)/(13*n)>=n/14,'112');T((111*111-8*111)/(13*111)<111/14,'111');
// walks through given colours; the machine
T(S.altWalk(12,[1,3,2,5],0).loop===-1&&S.altWalk(12,[3,4,5,6],0).loop===0&&S.altWalk(12,[2,6,4,1],0).loop===0,'walks');
for(const s of [5,17,99]){const R=S.machine(1000,500,70,2,1,s),L=R.log;T(!R.fail,'runs');T(L.map(q=>q.missing).join()==='1,10,19,18,17,16,15,14,13,12,11,10,1','missing');T(L.at(-1).stock===501&&L.at(-1).rain===280&&L.at(-1).closed===37,'end');
 const lk=[...R.links,...R.boxes.filter(o=>o.closed).flatMap(o=>{const [x,X,a,e]=o.base;return[[x,mod(-X,1000)],[X,mod(-a,1000)],[a,mod(-e,1000)],[e,mod(-x,1000)]]})],col=lk.map(([x,y])=>mod(x+y,1000)),row=[...lk.map(q=>q[0]),...R.stock],cl=[...lk.map(q=>q[1]),...R.stock.map(z=>mod(-z,1000))];T(new Set(col).size===280&&!col.includes(0),'rainbow');T(new Set(row).size===781&&new Set(cl).size===781,'matching');const all=new Set([...R.all0,...R.rows]);T(row.every(x=>all.has(x))&&all.size===782,'covers')}
for(let w=1;w<30;w++){let miss=w,st=0,rb=0;for(let i=0;i<w;i++){st+=10;rb-=9;miss+=9}while(miss>10){st-=1;rb+=1;miss--}st-=10;rb+=9;miss-=9;T(miss===1&&st===0&&rb===w-1,'balance '+w)}
// Lemma 8 rounding, the final sum, Theorem 17, triples
for(let a=1;a<=100;a++)T((1+a/100)**(100/a)>=2-1e-12&&Math.ceil(100/a)<=200/a,'doubling');for(const [n,b,m,w] of [[1000,10,120,2],[5000,40,900,9]])T(n-4*b-m-w+4*b+w-1+m===n-1,'sum');
for(const [n,d] of [[6,2],[25,4],[100,9]])T(d*d+d<=n&&(d+1)**2+d+1>n,'root');
for(let p=0;p<9;p++)for(let q=p+1;q<9;q++)T(S.ST9.filter(t=>t.includes(p)&&t.includes(q)).length===1,'triples');for(let g=0;g<4;g++)T(new Set(S.ST9.slice(3*g,3*g+3).flat()).size===9,'parallel');
{const {T:t,x1,x2,c0,row,c1}=S.chainEx,L=S.EXL,u=t.slice();T(good(L,t),'before');u[row]=-1;u[x1]=c0;u[x2]=c1;T(good(L,u)&&u.filter(x=>x>=0).length===6,'after')}
T(S.ARR.every(r=>new Set(r).size===5)&&span(5).every(j=>new Set(S.ARR.map(r=>r[j])).size===5)&&has(S.ARR,0),'array');
console.log(ok+' passed, '+bad+' failed');process.exit(bad?1:0);
