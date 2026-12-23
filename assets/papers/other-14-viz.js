'use strict';
(() => {
const phi=(Math.sqrt(5)-1)/2,H=x=>x<=0||x>=1?0:-x*Math.log(x)-(1-x)*Math.log1p(-x);
const a=x=>phi*H(x*x),b=x=>x*H(x),gap=x=>a(x)-b(x),L=x=>2*phi*(1-x*x)*Math.log(x**-2-1)-4*phi-2*x*x*Math.log(x)+2*(x*x-1)*Math.log1p(-x)+x+2*Math.log(x)+1;
const grid=[0.7598, 0.76, 0.7603, 0.7606, 0.7609, 0.7613, 0.7617, 0.7621, 0.7626, 0.7631, 0.7637, 0.7643, 0.765, 0.7657, 0.7665, 0.7673, 0.7682, 0.7692, 0.7702, 0.7713, 0.7725, 0.7738, 0.7752, 0.7766, 0.7781, 0.7797, 0.7814, 0.7832, 0.7851, 0.7871, 0.7892, 0.7913, 0.7935, 0.7958, 0.7982, 0.8007, 0.8033, 0.806, 0.8088, 0.8116, 0.8145, 0.8175, 0.8206, 0.8237, 0.8269, 0.8301, 0.8334, 0.8368, 0.8402, 0.8437, 0.8472, 0.8507, 0.8543, 0.8579, 0.8615, 0.8651, 0.8688, 0.8725, 0.8762, 0.8799, 0.8836, 0.8873, 0.8909, 0.8945, 0.8981, 0.9017, 0.9052, 0.9087, 0.9122, 0.9156, 0.919, 0.9223, 0.9256, 0.9288, 0.9319, 0.935, 0.938, 0.9409, 0.9437, 0.9465, 0.9492, 0.9518, 0.9543, 0.9567, 0.959, 0.9612, 0.9633, 0.9654, 0.9674, 0.9693, 0.9711, 0.9728, 0.9744, 0.9759, 0.9773, 0.9787, 0.98];
function plot(g,i,last,f,lo,hi,max,title){
  const x=t=>29+265*(t-lo)/(hi-lo),y=v=>150-116*v/max,t=lo+(hi-lo)*i/last;
  g.line(29,22,29,150);g.line(29,150,296,150);
  g.text(29,169,lo.toFixed(3));g.text(294,169,hi.toFixed(3));
  let d='';
  for(let j=0;j<=200;j++){const z=lo+j*(hi-lo)/200;d+=(j?'L':'M')+x(z)+' '+y(f(z))}
  g.path(d,'teal',2.5);g.line(x(t),y(f(t)),x(t),150,'gold',1.5,true);g.circle(x(t),y(f(t)),4,'gold');
  g.text(160,13,title+'('+t.toFixed(3)+') = '+f(t).toFixed(6),'ink',14);
  return t;
}
window.paperScenes={
 union:{title:'Union of two independent draws',last:8,draw(i,g){
   const names=['∅','{a}','{a,b}'],c=['purple','teal','gold'],counts=[0,0,0];
   for(let j=0;j<3;j++){g.text(99+j*65,15,names[j]);g.text(39,52+51*j,names[j])}
   for(let j=0;j<9;j++){
    const r=Math.floor(j/3),k=j%3,n=Math.max(r,k);
    if(j<=i)counts[n]++;
    g.rect(70+k*65,31+r*51,58,42,j<=i?c[n]:'mist');
    if(j<=i)g.text(99+k*65,52+r*51,names[n],'white',14)
   }
   return 'Union counts for ∅, {a}, {a,b} are '+counts.join(', ')+'. '+(i===8?'Unequal weights mean entropy has fallen.':'Each cell represents one equally likely pair.');
 }},
 entropy:{title:'Uncertainty of one bit',last:20,draw(i,g){
   plot(g,i,20,H,0,1,.7,'H');return i===10?'A fair coin gives the highest point.':'Swapping the two outcomes gives the same entropy at '+(1-i/20).toFixed(2)+'.';
 }},
 atoms:{title:'Hold the mean at one half',last:10,draw(i,g){
   const w=[i/20,1-i/10,i/20];g.line(14,145,306,145);
   w.forEach((v,j)=>{let x=62+j*98;g.rect(x-23,145-115*v,46,115*v,'teal');g.text(x,132-115*v,v.toFixed(2));g.text(x,165,'x = '+j/2,'muted')});
   return 'The two end masses each gain half of what leaves the middle. The mean stays at '+(w[1]/2+w[2]).toFixed(2)+'.';
 }},
 square:{title:'A square below its chord',last:10,draw(i,g){
   const p=i/10;g.line(30,151,286,32,'gold',2);
   g.path('M30 151 Q158 151 286 32','teal',2.5);
   g.line(30+256*p,151-119*p,30+256*p,151-119*p*p,'purple',3);
   for (const v of [p,p*p])g.circle(30+256*p,151-119*v,4,'ink');
   g.text(46,17,'p = '+p.toFixed(1));g.text(165,171,'0                                         1');
   return 'Mixing the squares gives '+p.toFixed(2)+'. Squaring the mixture gives '+(p*p).toFixed(2)+'. The difference is '+(p-p*p).toFixed(2)+'.';
 }},
 arch:{title:'A quadratic with negative leading term',last:10,draw(i,g){
   const t=i/10;g.line(25,141,295,141);g.path('M30 141 Q160 -89 290 141','teal',3);
   g.circle(30+t*260,141-460*t*(1-t),5,'gold');g.text(30,164,'y');g.text(290,164,'x');
   return 'A model arch with zero endpoints has height '+(t*(1-t)).toFixed(2)+' here. Raising either endpoint can only lift its interior.';
 }},
 gap:{title:'Figure 1 · The entropy gap',last:28,draw(i,g){
   const t=plot(g,i,28,gap,phi,1,.01,'G');return i===0||i===28?'At this endpoint the two entropies balance.':'The upper term is '+a(t).toFixed(6)+' and the lower term is '+b(t).toFixed(6)+'.';
 }},
 curvature:{title:'Table 1 · Recompute the numerator',last:34,draw(i,g){
   const x=plot(g,i,34,L,.6,.77,.13,'L');return 'Sample '+(i+1)+' of 35. Allowing for 0.001 error and 18.1 ÷ 400 drift leaves '+(L(x)-.001-18.1/400).toFixed(5)+'.';
 }},
 crosscheck:{title:'Table 2 · Compare neighbouring rows',last:95,draw(i,g){
   const u=grid[i],v=grid[i+1],lo=b(v),hi=a(u);
   const y=x=>136-97*(x-lo)/(hi-lo);
   g.line(67,32,67,144);g.line(253,32,253,144);
   for(let [f,c] of [[a,'teal'],[b,'purple']]){
    g.line(67,y(f(u)),253,y(f(v)),c,2);
    for(let [x,t] of [[67,u],[253,v]])g.circle(x,y(f(t)),4,c);
   }
   g.line(67,y(b(u)),253,y(b(u)),'purple',1,true);
   g.line(67,y(a(v)),253,y(a(v)),'teal',1,true);
   g.text(160,15,'Gap   '+(a(v)-b(u)).toFixed(8),'ink',15);
   g.text(67,162,u.toFixed(4));g.text(253,162,v.toFixed(4));
   return 'Interval '+(i+1)+'. Upper curve on the right gives '+a(v).toFixed(7)+'. Lower curve on the left gives '+b(u).toFixed(7)+'. Scale adjusts to this interval.';
 }}
};
})();
