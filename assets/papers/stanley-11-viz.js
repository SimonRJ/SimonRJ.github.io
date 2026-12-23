// Pictures for the Stanley-11 explanation.
(()=>{
'use strict';
const {scene,steps,widget,lesson}=W;
const P={'x₁ · x₁  (213, 213)':'S₃₁₂','x₁ · (x₁ + x₂)  (213, 132)':'S₂₃₁ + S₃₁₂','(x₁ + x₂)²  (132, 132)':'S₂₃₁₄ + S₁₄₂₃','x₁x₂ · (x₁ + x₂)  (231, 132)':'S₂₄₁₃','x₁² · (x₁ + x₂)  (312, 132)':'S₃₂₁ + S₄₁₂₃','x₁x₂ · x₁x₂  (231, 231)':'S₃₄₁₂','1342 times 1342':'S₁₄₅₂₃ + S₂₃₅₁₄','2143 times 1324':'S₂₃₄₁ + S₃₁₄₂ + S₂₄₁₃ + S₄₁₂₃'};
const inv=w=>{const D=[];w.forEach((a,i)=>w.forEach((b,j)=>{if(i<j&&a>b)D.push([i+1,j+1])}));return D};
function grid(g,x,y,s,n,boxes,o={}){for(let i=0;i<n;i++)for(let j=0;j<n;j++)g.rect(x+j*s,y+i*s,s-1.5,s-1.5,j>i?'mist':'none',j>i?'none':'line',2);boxes.forEach(([i,j],k)=>g.cell(x+(j-1)*s,y+(i-1)*s,s-1.5,s-1.5,o.text?.(k)??'',o.fill?.(k)||'teal','white',Math.min(13,s*.45)))}
widget('product','Products of Schubert polynomials',t=>{
 const c=t.canvas(110);let k=Object.keys(P)[2],out;const go=()=>{const g=c.clear(),T=P[k].split(' + ');const w=300/T.length;T.forEach((s,j)=>{const p=[...s.slice(1)].map(q=>'₀₁₂₃₄₅₆'.indexOf(q)),b=Math.min(16,(w-14)/p.length),x=12+j*w+(w-b*p.length)/2;g.text(12+j*w+w/2,14,s,'teal',14,'middle',700);grid(g,x,28,b,p.length,inv(p))});out('The product is '+P[k]+'. Under each term you see the diagram of its permutation. All have the same number of boxes.')};
 t.pick('Product',Object.keys(P),v=>{k=v;go()}).value=k;out=t.say();go();
});
function placements(A,B){const R=[];const r=[];(function go(k){if(k===A.length){R.push(r.slice());return}B.forEach((b,c)=>{if(!r.includes(c)&&b[0]<=A[k][0]&&b[1]>=A[k][1]){r[k]=c;go(k+1);r.length=k}})})(0);return R}
const X={'132 and 132 to 231':[[1,3,2],[1,3,2],[2,3,1]],'1324 and 1423 to 2413':[[1,3,2,4],[1,4,2,3],[2,4,1,3]],'2143 and 1324 to 2413':[[2,1,4,3],[1,3,2,4],[2,4,1,3]],'132546 twice, to 231645':[[1,3,2,5,4,6],[1,3,2,5,4,6],[2,3,1,6,4,5]]};
widget('place','Placements, one by one',t=>{
 const c=t.canvas(136);let k=Object.keys(X)[3],at=0,out;
 const go=()=>{const g=c.clear(),[u,v,w]=X[k],n=w.length,Du=inv(u),Dv=inv(v),A=[...Du,...Dv],B=inv(w),L=placements(A,B),s=Math.min(28,96/n);at=(at%L.length+L.length)%L.length;const p=L[at];
  const f=k=>B[p[k]].join('');grid(g,8,24,s,n,Du,{text:f});grid(g,112,24,s,n,Dv,{text:k=>f(k+Du.length),fill:()=>'purple'});grid(g,216,24,s,n,B,{fill:c=>p.indexOf(c)<Du.length?'teal':'purple',text:c=>B[c].join('')});
  g.text(56,12,'u','teal',14);g.text(160,12,'v','purple',14);g.text(264,12,'w','ink',14);
  const name=(d)=>{const G={};A.forEach((b,i)=>{(G[(i<Du.length?'a':'b')+b[d]]??=[]).push(B[p[i]][d])});const s=h=>Object.keys(G).filter(q=>q[0]===h).sort().map(q=>G[q].sort().join('')).join(' ');return s('a')+' | '+s('b')};
  out('Placement '+(at+1)+' of '+L.length+'. Row name σ: '+name(0)+'. Column name τ: '+name(1)+'.')};
 t.pick('Example',Object.keys(X),v=>{k=v;at=0;go()}).value=k;const r=t.row();t.button('‹ Previous',()=>{at--;go()},r);t.button('Next ›',()=>{at++;go()},r);out=t.say();go();
});
const M=[[1,1,1,0,1],[1,1,1,0,1],[0,0,1,1,0],[0,0,2,0,0]],RN=['1 23','1 33','2 13','2 33'];
widget('odd','Find the odd rows',t=>{
 const c=t.canvas(196);let on=[1,0,0,0,0],out;
 const go=()=>{const g=c.clear(),x=66,y=34,s=36;on.forEach((v,j)=>{g.rect(x+j*s,y-6,s-3,4*32+8,v?'sand':'none','none',5);g.text(x+j*s+16,20,'τ'+'₁₂₃₄₅'[j],v?'gold':'muted',14)});g.text(272,20,'sum','ink',13);let first=-1;
  M.forEach((r,i)=>{const q=r.reduce((a,v,j)=>a+v*on[j],0);if(q%2&&first<0)first=i;g.text(30,y+i*32+13,RN[i],'ink',13);r.forEach((v,j)=>g.text(x+j*s+16,y+i*32+13,v,v?'ink':'line',15));g.node(272,y+i*32+13,q,q%2?(i===first?'gold':'teal'):'mist',13,q%2?'white':'muted')});
  out(first<0?'All sums are even. This choice shows nothing.':'The first odd sum is in row '+RN[first]+'. All rows above it are even, so this row is odd.'+(first===0?' Now try to find a second odd row.':' Rows 1 23 and 2 13 are the only odd rows, so the number is 2.'))};
 const r=t.row();on.forEach((v,j)=>t.button('τ'+'₁₂₃₄₅'[j],()=>{on[j]=1-on[j];go()},r));out=t.say();go();
});
steps('moves','A box is moved',['A box in row 3, column 4.','A row move: the box can go up. The result is a sum of three places, with the numbers x as weights.','A column move: from each place the box can go right. Now it can reach six places.','To land on one given place there is exactly one term, for example x₂₃ · y₄₅ for row 2, column 5.'],(i,g)=>{
 const s=26,x=70,y=8,n=6,at=(a,b)=>[x+(b-1)*s+s/2,y+(a-1)*s+s/2];grid(g,x,y,s,n,[]);const put=(a,b,c)=>g.cell(x+(b-1)*s,y+(a-1)*s,s-1.5,s-1.5,'',c);
 if(i>1)for(let a=1;a<4;a++)for(let b=4;b<7;b++)put(a,b,i===3?'mint':'gold');if(i===1)for(let a=1;a<4;a++)put(a,4,'gold');put(3,4,'teal');if(i===3)put(2,5,'purple');
 if(i===1||i===2)g.arrow(...at(3,4),...at(1,4),'purple',2.5,4);if(i===2)g.arrow(...at(3,4),...at(3,6),'purple',2.5,4);if(i===3){g.arrow(...at(3,4),...at(2,4),'purple',2.5,4);g.arrow(...at(2,4),...at(2,5),'purple',2.5,4);g.text(282,48,'x₂₃ · y₄₅','purple',14)}
},170);
steps('cover','One exchange, three effects',['The permutation y = 3 2 5 1 4. Its boxes are its inversions.','Exchange the values 2 and 5 at the places p = 2 and q = 3. The result is t = 3 5 2 1 4.','One new box appears at (2, 3).','The box (3, 5) moves up to (2, 5), because the value 4 at place 5 lies between 2 and 5.','The box (1, 2) moves right to (1, 3), because the value 3 at place 1 lies between 2 and 5. Now we have the boxes of t.'],(i,g)=>{
 const y=[3,2,5,1,4],t=[3,5,2,1,4],w=i?t:y;w.forEach((v,j)=>g.cell(6+j*28,60,25,28,v,(j===1||j===2)&&i?'gold':'mist',(j===1||j===2)&&i?'white':'ink',15));
 let D=inv(y).map(b=>b.join());if(i>1)D.push('2,3');if(i>2)D=D.map(b=>b==='3,5'?'2,5':b);if(i>3)D=D.map(b=>b==='1,2'?'1,3':b);const hot=[,,'2,3','2,5','1,3'][i];grid(g,170,8,28,5,D.map(b=>b.split(',').map(Number)),{fill:k=>D[k]===hot?'gold':'teal'});
},156);
steps('layers','Layers and tests',['An upward space L. We look at its layers, one for each permutation, in the order ≺.','A test for the type s finds a copy of the block R at the layer s.','Two independent tests for the type t find two copies at the layer t.','If the found blocks fill everything, the space is sharp. Then the number of tests is the number of blocks.'],(i,g)=>{
 g.rect(70,8,170,146,'mist','line',8);const b=(x,y,w,h,s,on)=>g.cell(x,y,w,h,s,on?'teal':'white',on?'white':'line',14,on?'none':'line');b(78,112,154,34,'Rₛ',i>0);b(78,64,74,40,'Rₜ',i>1);b(158,64,74,40,'Rₜ',i>1);b(78,16,154,40,'…',i>2);
 if(i>0)g.arrow(300,129,238,129,'gold',2.5);if(i>1){g.arrow(300,76,238,76,'gold',2.5);g.arrow(300,94,238,94,'gold',2.5)}if(i>2)g.arrow(300,36,238,36,'gold',2.5);g.text(284,164-6,'tests','gold',12);g.text(36,129,'s','muted',14);g.text(36,84,'t','muted',14);
},166);
lesson({scene:'cover',frames:[0,1,2,4],title:'Boxes and exchanges',question:'In which directions do boxes move in this picture and in a placement?',options:['Up and to the right','Down and to the left','In all directions'],correct:0,link:'Upward moves act on the space. Moves to the right make the tests.',next:['place','odd','layers']});
})();
