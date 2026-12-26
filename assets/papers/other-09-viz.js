'use strict';
(() => {
  // Independent encoding of the gaps measured between the 720 valid starts in §3.
  // A digit counts unit shifts preceding a two-place move. F means five units and a three.
  const groups='555355551F5555F5555F5555332215555335555125555252553325555251555355551335555115551251355551153553555512555521553553253555513555511555532153555515';
  let witness='123456';
  const shift=k=>{witness+=witness.slice(-6).slice(0,k).split('').reverse().join('')};
  for(const group of groups){
    for(let j=0;j<(group==='F'?5:+group);j++) shift(1);
    shift(group==='F'?3:2);
  }
  shift(1);
  const seen=new Set(), scan=[];
  for(let i=0;i<=witness.length-6;i++) {
    const w=witness.slice(i,i+6),ok=new Set(w).size===6;
    if(ok) seen.add(w);
    scan.push({w,ok,total:seen.size});
  }
  function row(g,s,y,start=0,n=0,w=30,ink='teal'){
    [...s].forEach((d,k)=>{
      const x=160+(k-s.length/2)*w,active=k>=start && k<start+n;
      g.rect(x+1,y-16,w-2,32,active?ink:'mist');
      g.text(x+w/2,y,d,active?'white':'ink',17);
    });
  }
  const sum=[0,1,3,9,33,153,873,5913], tiny='123121321';
  const palindrome=['','1'];
  for(let n=2;n<=5;n++){
    const src=palindrome[n-1],included=new Set();
    let target='';
    for(let k=0;k<=src.length-(n-1);k++){
      const s=src.slice(k,k+n-1);
      if(new Set(s).size!==n-1||included.has(s)) continue;
      included.add(s);
      let overlap=s.length;
      while(overlap&&!target.endsWith(s.slice(0,overlap))) overlap--;
      target+=s.slice(overlap)+n+s;
    }
    palindrome.push(target);
  }
  const own={
    windows:{title:'Slide a window three places wide',last:6,draw(i,g){
      row(g,tiny,38,i,3);
      const list=['123','132','213','231','312','321'];
      let valid=0;
      list.forEach((s,j)=>{
        const x=40+j%3*85,y=92+Math.floor(j/3)*38;
        const found=tiny.indexOf(s)<=i;
        if(found) valid++;
        g.rect(x,y-15,70,30,found?'mint':'mist',tiny.indexOf(s)===i?'teal':'none');
        g.text(x+35,y,s,found?'teal':'muted',16);
      });
      g.text(160,170,valid+' of 6 found');
      const w=tiny.slice(i,i+3);
      return new Set(w).size===3?'At start '+(i+1)+', '+w+' is a new order.':'121 has two ones. Slide again to find the next order.';
    }},
    growth:{title:'Add one factorial at a time',last:6,draw(i,g){
      const n=i+1;
      for(let j=1;j<=7;j++){
        const y=20*j;
        g.text(28,y,j,'muted');
        if(j>n) continue;
        const w=17+Math.log(sum[j])*21;
        g.rect(50,y-7,w,14,j===n?'teal':'mint');
        g.text(60+w,y,sum[j],'ink',12,'start');
      }
      g.text(160,168,n<6?'F = '+sum[n]:'New length at most '+(sum[n]-1),n<6?'ink':'teal',15);
      return 'Add '+n+'! = '+(sum[n]-sum[n-1])+' to '+sum[n-1]+'. Bar widths use a log scale.'+(n>=6?' The counterexample saves one symbol.':'');
    }},
    rotate:{title:'Each block gives three rotations',last:5,draw(i,g){
      const group=i<3?'12312':'21321';
      row(g,group,39,i%3,3,39);
      const newOrder=group.slice(i%3,i%3+3);
      g.text(160,78,'Window '+newOrder,'teal',16);
      row(g,tiny,122,[0,1,2,4,5,6][i],3);
      g.text(160,163,'Merged word');
      return 'The old order '+group.slice(0,2)+' generates '+newOrder+'. The two blocks share the 2 in position five.';
    }},
    growWord:{title:'Build the five palindromes',last:4,draw(i,g){
      const word=palindrome[i+1];
      const rows=word.match(/.{1,22}/g);
      g.text(160,15,'n = '+(i+1)+'   ·   '+word.length+' digits');
      rows.forEach((s,r)=>[...s].forEach((digit,c)=>g.text(160+(c-(s.length-1)/2)*13,94+(r-(rows.length-1)/2)*19,digit,+digit===i+1?'teal':'ink',15)));
      g.text(160,174,'Newest digit in green','teal');
      return 'The generator inserts '+(i+1)+' at '+Array.from(word).filter(ch=>+ch===i+1).length+' position(s). Read the rows as one word.';
    }},
    prices:{title:'Find the longest overlap',last:4,draw(i,g){
      const back=i>1,k=back?i-2:i,s=back?'231':'123',t=back?'123':'231',ok=s.slice(k)===t.slice(0,3-k);
      [s,t].forEach((w,r)=>[...w].forEach((ch,c)=>{
        const pos=c+r*k,shared=pos>=k&&pos<3;
        const x=54+pos*42,y=37+r*46;
        g.rect(x,y-19,39,38,shared?ok?'teal':'red':'mist');
        g.text(x+19.5,y,ch,shared?'white':'ink',19);
      }));
      g.text(160,126,s+' → '+t+'   ·   shift '+k);
      g.text(160,160,ok?s+t.slice(3-k):'Overlap disagrees',ok?'teal':'red',16);
      return ok?'Match. Append '+t.slice(3-k)+' for a price of '+k+'.':'The digits above one another must agree. Try moving the lower row one step right.';
    }},
    circuit:{title:'Turn a path into a tour',last:6,draw(i,g){
      const route=['123','231','312','213','132','321'], pts=[[64,33],[160,33],[256,33],[256,149],[160,149],[64,149]],cost=[1,1,2,1,1,0];
      let bill=0;
      for(let j=0;j<i;j++){
        const [x,y]=pts[j],[a,b]=pts[(j+1)%6],dx=Math.sign(a-x)*25,dy=Math.sign(b-y)*16,colour=j===5?'gold':'teal';
        g.arrow(x+dx,y+dy,a-dx,b-dy,colour);
        g.text((x+a)/2+(dy?17:0),(y+b)/2-(dx?15:0),cost[j],colour);
        bill+=cost[j];
      }
      pts.forEach(([x,y],j)=>{g.rect(x-23,y-14,46,28,j<=i?'mint':'mist');g.text(x,y,route[j])});
      g.text(160,91,'Price '+bill,'ink',17);
      return i===6?'The orange trip home is free. Cut here to recover the path.':'First window costs three. The path has added '+bill+' more digits.';
    }},
    certificate:{title:'Check the actual 872-digit witness',last:29,poster:29,draw(i,g){
      const end=Math.min(866,i*30), rowData=scan[end];
      scan.forEach((s,j)=>g.rect(9+(j%51)*5.93,8+Math.floor(j/51)*5.35,4.85,4.5,j>end?'mist':s.ok?'teal':'gold','none',0.5));
      row(g,rowData.w,126,0,6,34,rowData.ok?'teal':'gold');
      g.text(160,165,rowData.total+' distinct orders   ·   '+(end+1)+' starts');
      return i===29?'All 720 orders found in '+witness.length+' digits. The 147 orange starts have repeated digits.':'Each square tests a six-digit window. Read across each row. The last one begins at position '+(end+1)+'.';
    }},
    jumps:{title:'Why some windows cost three',last:2,draw(i,g){
      const pos=[0,5,62][i],k=i+1;
      row(g,witness.slice(pos,pos+6),32,0,k,34,'gold');
      row(g,witness.slice(pos+k,pos+k+6),90,6-k,k,34,'gold');
      row(g,witness.slice(pos,pos+6+k),152,6,k,31,'gold');
      return 'At position '+(pos+1)+', remove the first '+k+' digit(s) and append them in reverse order. The bottom row shows the resulting overlap.';
    }}
  };
  window.paperScenes=Object.assign(window.paperScenes||{},own);
})();

// Pictures for the notes. Orders, weights and routes are computed here; See also checks/other-09.js.
(()=>{
'use strict';
const {steps,widget}=W;
const mn=v=>String(v).replace(/-/g,'−'),cl=(v,a,b)=>Math.max(a,Math.min(b,v)),args=(t,d)=>{const a=t.arg==null||t.arg===''?[]:String(t.arg).split(',').map(Number);return d.map((v,i)=>i<a.length&&!isNaN(a[i])?a[i]:v)},sup=n=>String(n).replace(/\d/g,q=>'⁰¹²³⁴⁵⁶⁷⁸⁹'[q]),sub=n=>String(n).replace(/\d/g,q=>'₀₁₂₃₄₅₆₇₈₉'[q]);
const memo=f=>{const m=new Map();return(...a)=>{const k=a.join();if(!m.has(k))m.set(k,f(...a));return m.get(k)}},sel=(t,l,o,v,f)=>{const s=t.pick(l,o,x=>f(+x));s.value=String(v);return s};
const range=n=>Array.from({length:Math.max(0,n)},(_,i)=>i),sum=a=>a.reduce((x,y)=>x+y,0),prod=a=>a.reduce((x,y)=>x*y,1);
const nd=(g,x,y,s,f='white',r=12)=>g.node(x,y,s,f,r,['gold','teal','purple','ink','red'].includes(f)?'white':'ink','line');
const f2=v=>mn((+v).toFixed(2)),f3=v=>mn((+v).toFixed(3)),sci=v=>{if(!v)return'0';const e=Math.floor(Math.log10(Math.abs(v)));if(e>-4&&e<5)return mn(+v.toPrecision(3));return mn((v/10**e).toFixed(2))+' · 10'+(e<0?'⁻':'')+sup(Math.abs(e))};
const curve=(g,f,a,b,X,Y,c='teal',w=2.5,N=80)=>{let d='',pen=0;for(let i=0;i<=N;i++){const x=a+(b-a)*i/N,y=f(x);if(!isFinite(y)){pen=0;continue}d+=(pen?'L':'M')+X(x).toFixed(1)+' '+Y(y).toFixed(1);pen=1}g.path(d,c,w)};
const gcd=(a,b)=>b?gcd(b,a%b):Math.abs(a),dist=x=>Math.abs(x-Math.round(x));

const SY='1234567',allP=n=>{const r=[],go=(a,b)=>b?[...b].forEach(c=>go(a+c,b.replace(c,''))):r.push(a);go('',SY.slice(0,n));return r},fac=n=>n<2?1:n*fac(n-1),FS=n=>n?fac(n)+FS(n-1):0;
const good=(w,n)=>range(w.length-n+1).filter(i=>new Set(w.slice(i,i+n)).size===n),glue=(s,t)=>{let k=0;while(s.slice(k)!==t.slice(0,s.length-k))k++;return k};
const growW=(w,n)=>{let out='';const S=new Set();good(w,n-1).forEach(i=>{const s=w.slice(i,i+n-1);if(S.has(s))return;S.add(s);const c=s+n+s;let k=n-1;while(k&&!out.endsWith(c.slice(0,k)))k--;out+=c.slice(k)});return out};
const PAL=['','1'];for(let n=2;n<6;n++)PAL.push(growW(PAL[n-1],n));
const cells=(g,w,y,x0,s,col)=>[...w].forEach((c,i)=>g.cell(x0+i*s,y,s-2,s-2,c,col(i),['gold','teal','purple'].includes(col(i))?'white':'ink',Math.min(17,s*.62)));
widget('try3','Do all orders occur?',t=>{const c=t.canvas(150);const W=['123121321','123213','123132213','12312132','121'];let [k]=args(t,[0]),out;const go=()=>{const g=c.clear(),w=W[k],P=allP(3);cells(g,w,14,160-w.length*15,30,()=>'mist');P.forEach((p,i)=>{const h=w.includes(p);g.cell(22+(i%3)*94,66+Math.floor(i/3)*40,88,34,p,h?'mint':'rose',h?'teal':'red',17)});const n=P.filter(p=>w.includes(p)).length;out(`${w} has ${w.length} digits and contains ${n} of the 6 orders. `+(n===6?'It is a superpermutation.':'The red ones are missing.'))};sel(t,'Word',W.map((w,i)=>[i,w]),k,v=>{k=v;go()});out=t.say();go()});
widget('glue','How far must the second order move?',t=>{const c=t.canvas(130);const P=allP(4);let [a,b]=args(t,[0,9]),out;const go=()=>{const g=c.clear(),s=P[a],u=P[b],k=glue(s,u);cells(g,s,14,40,34,i=>i>=k?'teal':'mist');cells(g,u,52,40+34*k,34,i=>i<4-k?'teal':'gold');cells(g,s+u.slice(4-k),94,40,30,i=>i<4?'mist':'gold');out(`${s}, then ${u}: the last ${4-k} digits of the first are the first ${4-k} of the second. The weight is ${k}: `+(k===1?'one new digit.':`${k} new digits.`))};sel(t,'From',P.map((p,i)=>[i,p]),a,v=>{a=v;go()});sel(t,'to',P.map((p,i)=>[i,p]),b,v=>{b=v;go()});out=t.say();go()});
const HX=range(6).map(i=>[110+76*Math.sin(i*Math.PI/3),100-76*Math.cos(i*Math.PI/3)]),R3=['123','231','312','213','132','321'];
widget('graph3','Every order is a town',t=>{const c=t.canvas(200);let [m]=args(t,[0]),out;const go=()=>{const g=c.clear();R3.forEach((s,i)=>R3.forEach((u,j)=>{if(i===j)return;const w=glue(s,u);if(m&&w!==m)return;const [x,y]=HX[i],[a,b]=HX[j],L=Math.hypot(a-x,b-y),dx=(a-x)/L,dy=(b-y)/L,o=4;g.arrow(x+dx*21-dy*o,y+dy*15+dx*o,a-dx*23-dy*o,b-dy*17+dx*o,['','teal','gold','line'][w],w===3?1:2)}));R3.forEach((s,i)=>{g.rect(HX[i][0]-21,HX[i][1]-13,42,26,'white','ink',5);g.text(...HX[i],s,'ink',15)});[['1','teal'],['2','gold'],['3','muted']].forEach(([s,q],i)=>g.text(262,64+i*30,'weight '+s,q,15));out(m?`Arrows of weight ${m} only: ${R3.reduce((q,s)=>q+R3.filter(u=>u!==s&&glue(s,u)===m).length,0)} of the 30.`:'6 orders and 30 arrows. From each town an arrow goes to each other town.')};sel(t,'Show',[[0,'all'],[1,'weight 1'],[2,'weight 2'],[3,'weight 3']],m,v=>{m=v;go()});out=t.say();go()});
steps('patho','Close the path for free',['We look for a path that visits every town once. It may end anywhere.','A solver wants a round trip instead. The way home would cost something.','So set the price of every road into o to 0. Then the way home is free.','The cheapest round trip, cut before o, is the cheapest path that starts at o.'],(i,g)=>{const X=range(6).map(j=>[40+j*48,60]);range(5).forEach(j=>g.arrow(X[j][0]+14,60,X[j+1][0]-15,60,'teal',2.5));X.forEach((p,j)=>nd(g,...p,j?'':'o',j?'white':'gold',13));if(i>0){g.path('M280 76C260 140 60 140 41 78',i===3?'line':i===1?'red':'purple',2.5);g.poly([[36,86],[41,76],[48,85]],i===3?'line':i===1?'red':'purple');g.text(160,112,i===1?'price ?':i===2?'price 0':'✂',i===1?'red':i===2?'purple':'ink',16)}},140);
const seedR=s=>()=>(s=(s*1103515245+12345)%2147483648)/2147483648,LUCK=memo(k=>{const n=k[0],R=seedR(k[1]*7919+17),P=allP(n);let s=P[0],w=n;const left=new Set(P.slice(1));while(left.size){let b=99,C=[];left.forEach(u=>{const d=glue(s,u);if(d<b){b=d;C=[u]}else if(d===b)C.push(u)});if(R()<.04){C=[...left].filter(u=>glue(s,u)<=2);if(!C.length)C=[...left]}const u=C[Math.floor(R()*C.length)];w+=glue(s,u);left.delete(u);s=u}return w});
widget('luck','Many quick tries',t=>{const c=t.canvas(156);let [m]=args(t,[12]),out;const go=()=>{const g=c.clear(),V=range(m).map(i=>LUCK([4,i+1])),lo=33,Y=v=>132-(v-32)*8;g.line(26,Y(lo),308,Y(lo),'gold',1.8,1);g.text(22,Y(lo),33,'gold',13,'end');let b=99;V.forEach((v,i)=>{const nb=v<b;b=Math.min(b,v);g.circle(36+i*268/39,Math.max(8,Y(v)),4.5,nb?'purple':'teal')});g.text(300,148,'tries','muted',12,'end');out(`${m} random routes through the 24 orders of 4 symbols. The shortest word so far has ${b} digits. The best possible is 33. A purple point is a new record.`)};t.slider('Tries:',1,40,m,v=>{m=v;go()});out=t.say();go()});
steps('swap','Improve a route',['A quick solver starts with some route.','It removes a few roads. The route falls into pieces.','It joins the pieces in another way. The direction of travel stays the same.','If the new route is cheaper, keep it. Repeat until nothing helps.'],(i,g)=>{const P=range(9).map(j=>[160+110*Math.sin(j*Math.PI*2/9),78-62*Math.cos(j*Math.PI*2/9)]),A=(a,b,c)=>{const [x,y]=P[a],[u,v]=P[b],L=Math.hypot(u-x,v-y);g.arrow(x+(u-x)/L*11,y+(v-y)/L*11,u-(u-x)/L*13,v-(v-y)/L*13,c,2.4)};range(9).forEach(j=>{const cut=[2,5,8].includes(j);if(!cut)A(j,(j+1)%9,'teal');else if(i===0)A(j,(j+1)%9,'teal');else if(i===1){g.line(...P[j],...P[(j+1)%9],'red',1.5,1)}});if(i>1){A(2,6,'gold');A(8,3,'gold');A(5,0,'gold')}P.forEach(p=>g.circle(...p,8,'white','ink'))},160);
steps('double','Every town becomes two',['One-way roads: from a to b costs 1, from b to a costs 3.','Split each town into an entry and an exit. They are tied together by a very cheap road.','A road from a to b joins the exit of a and the entry of b. Now each road costs the same both ways.','A tour must use the cheap roads, so it goes through each town properly. The number of towns has doubled.'],(i,g)=>{if(i===0){nd(g,80,70,'a','teal',18);nd(g,240,70,'b','purple',18);g.arrow(100,60,220,60,'teal',2.5);g.arrow(220,82,100,82,'purple',2.5);g.text(160,46,'1','teal',16);g.text(160,98,'3','purple',16)}else{[[80,'a','teal'],[240,'b','purple']].forEach(([x,s,c])=>{nd(g,x,36,s,c,16);nd(g,x,104,s+"'",'white',16);g.line(x,53,x,87,'gold',4);});g.text(50,70,'cheap','gold',12);g.text(275,70,'cheap','gold',12);if(i>1){g.line(94,96,227,44,'purple',2.5);g.line(94,44,227,96,'teal',2.5);g.text(184,50,'3','purple',15);g.text(184,92,'1','teal',15)}if(i>2)g.text(160,134,'2 towns → 4,   720 → 1440','ink',14)}},148);
widget('waste','What a few spare symbols buy',t=>{const c=t.canvas(164);const T=[4,8,12,14,18,20,24];let [w]=args(t,[3]),out;const go=()=>{const g=c.clear();T.forEach((v,i)=>{g.rect(40+i*37,136-v*5,30,v*5,i===w?'gold':i<w?'teal':'mint','none',3);g.text(55+i*37,126-v*5,v,'ink',14);g.text(55+i*37,150,i,'muted',13)});g.line(30,16,304,16,'purple',1.5,1);out(`With ${w} spare symbols a word can hold at most ${T[w]} of the 24 orders of 4 symbols. `+(w===6?'Now all 24 fit: length 3 + 24 + 6 = 33.':'That is not all of them.'))};t.slider('Spare symbols:',0,6,w,v=>{w=v;go()});out=t.say();go()});
const KN=[[1,1,1,1],[2,3,3,3],[3,9,9,9],[4,33,33,33],[5,153,153,153],[6,867,872,873],[7,5884,5906,5913]];
widget('known','What is known today?',t=>{const c=t.canvas(120);let [n]=args(t,[6]),out;const go=()=>{const g=c.clear(),[,a,b,F]=KN[n-1];if(a===b){g.text(160,40,a,'teal',34);g.text(160,82,'exact','teal',16)}else{const X=v=>40+240*(v-a)/(F-a);g.line(40,60,280,60,'mint',12);g.line(X(b),60,X(F),60,'rose',12);[[a,'teal','at least'],[b,'gold','found'],[F,'red','guess']].forEach(([v,q,s],i)=>{g.circle(X(v),60,6,q);const x=X(v)+(n===6?[0,-16,18][i]:0);g.text(x,34+(i===2?0:0),v,q,14);g.text(x,86,s,q,12)})}out(a===b?`${n} symbol${n>1?'s':''}: the shortest length is ${a}.`:`${n} symbols: the shortest length lies between ${a} and ${b}. The old guess was ${F}. These bounds were found in the years after this paper, except 872.`)};t.slider('Symbols:',1,7,n,v=>{n=v;go()});out=t.say();go()});
widget('routes','How many routes are there?',t=>{const c=t.canvas(130);let [n]=args(t,[4]),out;const go=()=>{const N=fac(n);let l=0;for(let i=2;i<N;i++)l+=Math.log10(i);const g=c.clear();range(N).forEach(i=>{const s=n<4?26:n<5?18:n<6?10:6.6,q=Math.floor(280/s);g.circle(22+(i%q)*s,16+Math.floor(i/q)*s,s*.36,i?'teal':'gold')});out(`${n} symbols: ${N} towns. Start at the gold one. The number of possible routes ${l<15?'is '+Math.round(10**l).toLocaleString('en'):'has '+(Math.floor(l)+1)+' digits'}.`)};sel(t,'Symbols',[3,4,5,6].map(x=>[x,x]),n,v=>{n=v;go()});out=t.say();go()});
widget('block','One order grows into n orders',t=>{const c=t.canvas(140);const L=[['12',3],['21',3],['123',4],['213',4],['1234',5],['4321',5]];let [k,j]=args(t,[2,0]),out;const go=()=>{const g=c.clear(),[s,n]=L[k];j=Math.min(j,n-1);const w=s+n+s,e=32,x=160-w.length*e/2;cells(g,w,34,x,e,i=>i===s.length?'gold':i>=j&&i<j+n?'mint':'mist');g.rect(x+j*e-1,31,n*e,e+4,'none','teal',5);g.text(160,16,s+' '+n+' '+s,'muted',14);g.text(160,104,range(n).map(i=>w.slice(i,i+n)).join('  '),'ink',n>4?12:14);out(`Window ${j+1} of ${n}: ${w.slice(j,j+n)}. The first digit goes to the end each time. ${n} orders come from ${w.length} digits.`)};sel(t,'Order',L.map((l,i)=>[i,l[0]]),k,v=>{k=v;go()});t.slider('Window:',1,5,j+1,v=>{j=v-1;go()});out=t.say();go()});
widget('rename','Exchange the names',t=>{const c=t.canvas(120);const Q=allP(3);let [k]=args(t,[3]),out;const go=()=>{const g=c.clear(),q=Q[k],a='123121321',b=[...a].map(x=>q[x-1]).join('');cells(g,a,14,25,30,()=>'mist');cells(g,b,66,25,30,i=>['','mint','lilac','sand'][a[i]]);out(`Replace 1, 2, 3 by ${[...q].join(', ')}: ${b}. It is again a superpermutation of length 9. Such words count as the same.`)};sel(t,'New names',Q.map((q,i)=>[i,[...q].join(', ')]),k,v=>{k=v;go()});out=t.say();go()});
steps('pipe','From the script to the word',['A script writes down all towns and prices for 6 symbols: 720 towns.','The solver searches for a cheap round trip.','A second script turns the trip into a word.','A third script cuts the word into its orders. Sorted, they can be compared with the full list.'],(i,g)=>{const L=[['mkatsp.py','6.atsp'],['LKH','tour of weight 866'],['printtour.py','872 digits'],['splitsuperperm.py','720 orders ✓']];L.forEach(([a,b],j)=>{if(j>i)return;g.cell(14,6+j*36,132,28,a,j===i?'gold':'mint',j===i?'white':'ink',13);g.arrow(150,20+j*36,176,20+j*36,'line',2);g.cell(180,6+j*36,130,28,b,j===i?'sand':'mist','ink',13)})},150);
widget('chain','Save one, save it for ever',t=>{const c=t.canvas(130);let [n]=args(t,[7]),out;const go=()=>{const g=c.clear();const w=280/(n-5);range(n-5).forEach(i=>{const m=6+i,x=20+i*w;g.text(x+w/2,16,'n = '+m,'muted',12);g.cell(x+2,28,w-4,30,FS(m).toLocaleString('en'),'rose','ink',Math.min(14,w/6));g.cell(x+2,78,w-4,30,(FS(m)-1).toLocaleString('en'),'mint','ink',Math.min(14,w/6));if(i)g.text(x,68,'+'+m+'!','gold',13)});out(`Upper row: the guess. Lower row: start with 872 and add ${range(n-6).map(i=>i+7+'!').join(', ')||'nothing yet'}. The difference stays 1.`)};t.slider('Up to n =',6,10,n,v=>{n=v;go()});out=t.say();go()});
widget('clock','How long did it take?',t=>{const c=t.canvas(130);const L=[['5 symbols, exact',1929.02/3600,'1929.02 seconds, about 32 minutes'],['6 symbols, search',9228*3/3600,'9228 runs of 2 to 4 seconds, between 5 and 10 hours'],['6 symbols, exact',100,'several days, then an error: no result']];let [k]=args(t,[1]),out;const go=()=>{const g=c.clear();L.forEach(([s,h],i)=>{const w=Math.min(170,60+Math.log10(h)*55);g.text(136,26+i*38,s,'ink',13,'end');g.rect(142,14+i*38,w,24,i===k?'gold':i===2?'rose':'teal','none',3)});out(L[k][2]+'. (Longer bars: longer time, not to scale.)')};sel(t,'Computation',L.map((l,i)=>[i,l[0]]),k,v=>{k=v;go()});out=t.say();go()});
})();
// Formulas in the headings of "The thread of the argument" keep their own layout: the page style meant for the small label also caught their inner spans.
for(const s of document.styleSheets)try{for(const r of s.cssRules)if(r.selectorText==='.p-flow li span:first-child')r.selectorText='.p-flow li>span:first-child'}catch(e){}
