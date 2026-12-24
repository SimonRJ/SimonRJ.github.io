// Pictures for the Stanley-25B explanation.
(()=>{
'use strict';
const {scene,steps,widget,lesson}=W;
const C=(n,k)=>{let r=1;for(let i=0;i<k;i++)r=r*(n-i)/(i+1);return Math.round(r)},big=x=>x.toLocaleString('en-US');
const w1=t=>t**3+3*C(t,2),w2=t=>3*t*t*C(t,2)+3*C(t,3)+3*C(t,2)**2,w3=t=>3*t*t*C(t,3)+3*t*C(t,2)**2+3*C(t,4)+6*C(t,3)*C(t,2)+C(t,2)**3;
// the network with t = 3: points A, B and two points on each of three long ways
const P={A:[24,80],B:[296,80],a1:[110,20],a2:[210,20],b1:[110,60],b2:[210,60],c1:[110,142],c2:[210,142]},E=[['A','a1'],['a1','a2'],['a2','B'],['A','b1'],['b1','b2'],['b2','B'],['A','c1'],['c1','c2'],['c2','B'],['A','B']];
widget('theta','Is it a flat?',t=>{
 const c=t.canvas(168);let S=new Set([0,2]),out;const go=()=>{const g=c.clear(),p={};Object.keys(P).forEach(k=>p[k]=k);const f=x=>{while(p[x]!==x)x=p[x];return x};let rk=0;E.forEach(([x,y],k)=>{if(!S.has(k)&&f(x)!==f(y)){p[f(x)]=f(y);rk++}});const bad=[...S].filter(k=>f(E[k][0])===f(E[k][1]));
  E.forEach(([x,y],k)=>{const miss=S.has(k),b=bad.includes(k),q=k===9?[[24,80],[160,102],[296,80]]:null,m=q?[160,96]:[(P[x][0]+P[y][0])/2,(P[x][1]+P[y][1])/2];if(q)g.path('M24 80Q160 112 296 80',miss?(b?'gold':'line'):'teal',miss?(b?4:1.3):4);else g.line(...P[x],...P[y],miss?(b?'gold':'line'):'teal',miss?(b?4:1.3):4);g.circle(...m,8.5,'white',miss?(b?'gold':'line'):'teal',1.5);g.text(...m,k+1,'ink',11)});Object.entries(P).forEach(([k,q])=>g.node(...q,k.length===1?k:'','purple',k.length===1?11:6));
  out((bad.length?'Not a flat: a gold line has connected ends.':'A flat of rank '+rk+'.')+' Missing lines: '+(S.size||'none')+'. The whole network has rank 7.')};
 const r=t.row();E.forEach((_,k)=>t.button(k+1,()=>{S.has(k)?S.delete(k):S.add(k);go()},r));out=t.say();go();
});
widget('dent','Three numbers',t=>{
 const c=t.canvas(176);let n=26,out;const go=()=>{const g=c.clear(),v=[w3(n),w2(n),w1(n)],L=v.map(Math.log10),q=v[0]*v[2]/v[1]**2,X=[60,160,260],Y=x=>158-x/L[0]*128;g.line(20,158,300,158,'line',1.5);X.forEach((x,i)=>{g.rect(x-26,Y(L[i]),52,158-Y(L[i]),['teal','purple','teal'][i],'none',3);g.text(x,Y(L[i])-9,big(v[i]),'ink',12);g.text(x,169,['W of r−3','W of r−2','W of r−1'][i],'muted',11)});g.line(X[0],Y(L[0]),X[2],Y(L[2]),'gold',2);out('Heights on a scale of powers of ten. The gold line joins the two neighbours. (W of r−3)·(W of r−1) divided by (W of r−2)² is '+q.toFixed(3)+(q>1?': more than 1, so the inequality fails.':': less than 1, so all is well.'))};
 t.slider('t',4,60,n,v=>{n=v;go()});out=t.say();go();
});
widget('tilt','From a dent to a valley',t=>{
 const c=t.canvas(176);let n=40,k=100,out;const go=()=>{const g=c.clear(),v=[w3(n)/k,w2(n),w1(n)*k],m=Math.max(...v),X=[60,160,260],ok=v[0]>v[1]&&v[2]>v[1],lo=w2(n)/w1(n),hi=w3(n)/w2(n);g.line(20,158,300,158,'line',1.5);X.forEach((x,i)=>{const h=v[i]/m*126;g.rect(x-28,158-h,56,h,i===1?(ok?'gold':'purple'):'teal','none',3);g.text(x,150-h,(v[i]/v[1]).toFixed(3),'ink',13);g.text(x,169,['W of k−1, divided by c','W of k','W of k+1, times c'][i],'muted',9.5)});out((ok?'A valley! Both neighbours are higher than the middle.':'No valley.')+' '+(lo<hi?'For t = '+n+' the valley appears for c between '+lo.toFixed(1)+' and '+hi.toFixed(1)+'.':'For this t no c gives a valley.'))};
 t.slider('t',20,60,n,v=>{n=v;go()});t.slider('c',30,190,k,v=>{k=v;go()});out=t.say();go();
});
steps('lift','Over each vector a tower',['Below: three vectors u, v and u + v of a set V. We see them from the side as three points on a line.','With p = 3 each of them gets a tower of three vectors, with first coordinate 0, 1 and 2.','The apex is one more vector. A flat with the apex contains full towers: it is vertical.','A flat without the apex takes one vector from each tower, by a linear rule: here 1, 1 and 1 + 1 = 2.'],(i,g)=>{
 const X=[80,160,240],Y=[104,76,48],N=['u','v','u + v'];g.line(40,144,280,144,'line',1.5);if(i===2)g.rect(142,16,36,102,'sand','gold',8);X.forEach((x,k)=>{g.node(x,144,'','teal',8);g.text(x,166,N[k],'ink',15);if(i>0)Y.forEach((y,s)=>{const on=i===3&&s===[1,1,2][k];g.circle(x,y,on?9:7,on?'gold':'purple');if(k===0)g.text(44,y,'s = '+s,'muted',12)})});if(i===2){g.node(160,26,'','red',8);g.text(174,26,'apex','red',14,'start')}if(i===3){g.line(80,76,160,76,'gold',2.5);g.line(160,76,240,48,'gold',2.5)}
},182);
const MS={'network with 4 points':[1,6,7,1],'Fano plane':[1,7,7,1],'any 2 of 5':[1,5,1],'long ways with t = 3':[1,10,45,111,153,111,36,1]},PF={'network with 4 points':[2,3,5,7],'Fano plane':[2],'any 2 of 5':[5,7],'long ways with t = 3':[2,3,5,7]};
widget('sum','Flats after the lift',t=>{
 const c=t.canvas(176);let k='network with 4 points',p=2,out,sp;const go=()=>{const g=c.clear(),V=MS[k],r=V.length-1,L=[[0,1],...Array.from({length:r+1},(_,j)=>[p**(j+1)*(V[j+1]||0),V[j]])],m=Math.max(...L.map(a=>a[0]+a[1])),lg=x=>Math.log10(1+x)/Math.log10(1+m)*122,w=300/L.length;g.line(8,150,312,150,'line',1.5);L.forEach(([a,b],i)=>{const h=lg(a+b),hb=(a+b)?h*Math.max(b/(a+b),.04):0;g.rect(10+i*w+2,150-h,w-6,h,'purple','none',2);g.rect(10+i*w+2,150-hb,w-6,hb,'gold','none',2);g.text(10+i*w+w/2-1,142-h,big(a+b),'ink',L.length>6?9:12);g.text(10+i*w+w/2-1,163,i,'muted',12)});out('p = '+p+'. '+L.map(([a,b],i)=>i?a+' + '+b:null).filter(Boolean).slice(0,3).join(', ')+' … Heights on a scale of powers of ten.')};
 const fill=()=>{sp.replaceChildren();PF[k].forEach(q=>sp.add(new Option(q,q)));p=PF[k][0]};
 t.pick('Matroid',Object.keys(MS),v=>{k=v;fill();go()});sp=t.pick('Prime number p',PF[k],v=>{p=+v;go()});out=t.say();go();
});
lesson({scene:'lift',frames:[0,1,2,3],title:'Two kinds of flats in the lift',question:'Why does each flat of rank i give p to the power i slanted flats?',options:['A linear function can take any of p values on each of i basis vectors','The apex can be moved to p places','There are p towers'],correct:0,link:'Together with the vertical flats this gives the formula with the extra term.',next:['theta','tilt','sum']});
})();
