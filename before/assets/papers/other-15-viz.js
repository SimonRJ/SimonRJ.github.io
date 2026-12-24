'use strict';
(() => {
const choose=(n,k)=>{let z=1;for(let j=0;j<k;j++)z*= (n-j)/(j+1);return Math.round(z)};
const row=(g,n,y,paint)=>{for(let j=0;j<n;j++){
 const w=290/n,x=15+j*w,fill=paint(j);
 g.rect(x,y,w-3,30,fill);g.text(x+w/2-1,y+15,j+1,['teal','red','purple','gold'].includes(fill)?'white':'ink',14);
}};
window.paperScenes={
 greedy:{title:'Try a greedy order',last:5,draw(i,g){
  g.text(160,19,'Visit vertices from left to right');
  row(g,5,44,j=>j>=i?'mist':j>=2?'teal':'red');
  for(const [k,a] of [[0,[0,1,2]],[1,[0,1,3]],[2,[0,1,4]],[3,[2,3,4]]]){
    const x=7+k*78;
    g.text(x+35,103,'Edge '+(k+1),'muted');
    a.forEach((j,p)=>{const c=j>=i?'mist':j>=2?'teal':'red';g.circle(x+12+p*23,130,10,c);g.text(x+12+p*23,130,j+1,c==='mist'?'ink':'white',11)});
  }
  return ['Unvisited vertices are grey. Teal represents blue.','1 stays red. No edge finishes yet.','2 also stays red.','3 must turn blue on edge 1.','4 must turn blue on edge 2.','5 saves edge 3 but makes the fourth edge entirely blue. Vertex 3 is the critical pivot.'][i];
 }},
 critical:{title:'Where could the pivot sit?',last:8,draw(i,g){
   row(g,9,25,j=>j<i?'mint':j===i?'gold':'sand');
   const c=j=>choose(j,3)*choose(8-j,3);
   for(let j=0;j<9;j++){const h=c(j)*4;g.rect(15+j*290/9,145-h,28,h,j===i?'teal':'line');g.text(29+j*290/9,160,c(j),'muted',12)}
   return 'Two four-vertex edges need three slots each. There are '+choose(i,3)+' left choices × '+choose(8-i,3)+' right choices = '+c(i)+' placements.';
 }},
 cover:{title:'Pairs covered by a vertex',last:4,draw(i,g){
   const pts=Array.from({length:6},(_,j)=>[160+107*Math.cos(j*Math.PI/3),92+78*Math.sin(j*Math.PI/3)]);
   const counts=[0,0,0,0,0,0];[[0,1],[2,3],[4,5],[0,4]].slice(0,i).forEach(([a,b])=>{counts[a]++;counts[b]++;g.line(...pts[a],...pts[b],'line')});
   pts.forEach(([x,y],j)=>{if(counts[j])g.line(x,y,160,92,counts[j]===1?'teal':'gold',counts[j]*2);g.circle(x,y,13,counts[j]?'teal':'mist');g.text(x,y,j+2,counts[j]?'white':'ink')});
   g.circle(160,92,16,'ink');g.text(160,92,1,'white');
   return i+' incident triples through 1 cover '+counts.filter(Boolean).length+' of 6 partners. Gold marks repeated pairs.';
 }},
 bounds:{title:'The three continuous bounds',last:20,draw(i,g){
  const funcs=[x=>140*x**4,x=>140*(1-x)**4,x=>670*(x*(1-x))**4],col=['purple','gold','teal'];
  const y=t=>148-12*Math.min(t,10);
  g.line(12,148,308,148);
  funcs.forEach((f,j)=>{const path=Array.from({length:101},(_,k)=>(k?'L':'M')+(12+k*2.96)+' '+y(f(k/100))).join(' ');g.path(path,col[j],2);g.text(55+105*j,14,['Last','First','Pair'][j],col[j])});
  let x=i/20,v=funcs.map(f=>f(x)),u=Math.min(...v);
  g.line(12+296*x,27,12+296*x,149,'muted',1,true);g.circle(12+296*x,y(u),5,col[v.indexOf(u)]);
  g.text(160,169,'x = '+x.toFixed(2));
  return 'For 28 five-element edges and 670 ordered pairs, the least integrand is '+u.toFixed(4)+'. Curves are clipped at 10. Integrate the lowest one.';
 }},
 lock:{title:'One, two or three marked vertices',last:3,draw(i,g){
  row(g,9,14,j=>[4,5,3].slice(0,i).includes(j)?'purple':'mist');
  const n=2**i-1;
  for(let j=0;j<n;j++){
    const a=160+(j-(n-1)/2)*42;
    g.rect(a-19,82,38,36,'mint');g.text(a,100,(j+1).toString(2).padStart(i,'0'),'teal');
  }
  g.text(160,151,n+' nonempty intersection types','ink',15);
  return 'Each bit tells whether an edge contains one marked vertex. Unmarked positions can still be shuffled.';
 }},
 catalan:{title:'From balanced splits to a minimum',last:6,draw(i,g){
  let n=i+3,m=choose(2*n+1,n)/(n+2);
  const rows=[['Edge size',n],['All choices',choose(2*n+1,n)],['Single-colour choices',n+2],['Quotient',m],['Round up',Math.ceil(m)]];
  rows.forEach(([k,v],j)=>{g.rect(12,8+j*35,296,30,j===3?'sand':'mist');g.text(21,23+j*35,k,'ink',14,'start');g.text(298,23+j*35,v,'ink',14,'end')});
  return 'The balanced split has '+n+' and '+(n+1)+' vertices. The quotient is half of Catalan number '+(n+1)+'.';
 }},
 distance:{title:'Distance to an integer',last:5,draw(i,g){
  let n=[6,8,14,18,30,32][i],m=choose(2*n+1,n)/(n+2);
  let t=m*(n-1)/(2*(2*n+1)),f=Math.round((t-Math.floor(t))*4)/4;
  // For high indices use the 2-adic information instead of rounding a giant quotient.
  if(n===30) f=.25;
  if(n===32) f=.5;
  const d=Math.min(f,1-f);
  g.text(160,23,'n = '+n,'ink',18);
  g.line(32,87,288,87,'ink',2);
  for(let j=0;j<5;j++){g.line(32+j*64,82,32+j*64,92,'ink');g.text(32+j*64,111,['0','¼','½','¾','1'][j])}
  g.line(f>.5?288:32,87,32+256*f,87,'teal',5);g.circle(32+256*f,87,7,'gold');
  g.text(160,144,'n × distance = '+n*d,'teal',15);
  return 'Fractional part of the target joint degree, between consecutive integers. Its nearest integer is '+d+' away.';
 }}
};
})();
