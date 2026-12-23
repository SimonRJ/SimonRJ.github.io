// Shared tools for the original solution readers: drawing, activities and in-page pictures.
(()=>{
'use strict';
const {id,skip=[]}=JSON.parse(document.querySelector('#paper-data').textContent);
const ns='http://www.w3.org/2000/svg';
const palette={ink:'#192c43',teal:'#007769',purple:'#6947ae',gold:'#b95b0a',red:'#b53e4b',blue:'#1f5fbf',muted:'#506479',
 mist:'#e9eef3',mint:'#c6eae0',sand:'#fae7b9',lilac:'#ddd2f4',rose:'#f6d3d3',sky:'#cfe1fa',line:'#aebec8',white:'#ffffff',none:'none'};
const col=c=>palette[c]||c;
const make=(tag,attrs,parent)=>{const n=document.createElementNS(ns,tag);for(const k in attrs)n.setAttribute(k,String(attrs[k]));if(parent)parent.appendChild(n);return n};
function painter(svg){
 const g={svg,
  line:(x1,y1,x2,y2,c='line',w=2,dash)=>make('line',{x1,y1,x2,y2,stroke:col(c),'stroke-width':w,'stroke-linecap':'round','stroke-dasharray':dash?'4 4':'none'},svg),
  arrow(x,y,u,v,c='teal',w=2,gap=0){const a=Math.atan2(v-y,u-x);if(gap){x+=gap*Math.cos(a);y+=gap*Math.sin(a);u-=gap*Math.cos(a);v-=gap*Math.sin(a)}
   const h=Math.min(8,Math.hypot(v-y,u-x)*.4);g.line(x,y,u,v,c,w);for(const b of [a+.54,a-.54])g.line(u,v,u-h*Math.cos(b),v-h*Math.sin(b),c,w)},
  circle:(cx,cy,r,fill='teal',edge='none',w=1.5)=>make('circle',{cx,cy,r,fill:col(fill),stroke:col(edge),'stroke-width':w},svg),
  rect:(x,y,width,height,fill='mist',edge='none',rx=4)=>make('rect',{x,y,width,height,fill:col(fill),stroke:col(edge),rx},svg),
  path:(d,edge='teal',w=2,fill='none',dash)=>make('path',{d,stroke:col(edge),'stroke-width':w,fill:col(fill),'stroke-linejoin':'round','stroke-linecap':'round','stroke-dasharray':dash?'4 4':'none'},svg),
  poly:(pts,fill='mint',edge='teal',w=1.5,op=1)=>make('polygon',{points:pts.map(p=>p.map(v=>v.toFixed(1)).join(',')).join(' '),fill:col(fill),stroke:col(edge),'stroke-width':w,'fill-opacity':op,'stroke-linejoin':'round'},svg),
  text(x,y,s,c='ink',size=13,anchor='middle',weight){const n=make('text',{x,y,'font-size':size,'text-anchor':anchor,'dominant-baseline':'central',fill:col(c)},svg);if(weight)n.setAttribute('font-weight',weight);n.textContent=s;return n},
  // A labelled dot, a labelled box and a row of bars cover most diagrams.
  node(x,y,s,fill='teal',r=13,c='white',edge='none'){g.circle(x,y,r,fill,edge);if(s!=='')g.text(x,y+.5,s,c,Math.min(14,r*1.15))},
  cell(x,y,w,h,s,fill='mist',c='ink',size=14,edge='none'){g.rect(x,y,w,h,fill,edge,3);if(s!==''&&s!=null)g.text(x+w/2,y+h/2+.5,s,c,size)},
  bars(vals,o={}){const {x=20,y=140,w=280,h=110,fill='teal',label,gap=3,values,size=11}=o,m=o.max||Math.max(1,...vals.map(Math.abs)),b=w/vals.length;
   vals.forEach((v,j)=>{const H=h*Math.abs(v)/m,f=typeof fill==='function'?fill(v,j):fill;
    g.rect(x+j*b+gap/2,v<0?y:y-H,b-gap,Math.max(H,.8),f,'none',2);
    if(values)g.text(x+j*b+b/2,v<0?y+H+8:y-H-8,values===true?v:values(v,j),'ink',size);
    if(label)g.text(x+j*b+b/2,y+(v<0?-9:11),label(v,j),'muted',size)});},
  // Rows of a partition, English style.
  shape(rows,o={}){const {x=20,y=20,s=20,paint}=o;rows.forEach((n,r)=>{for(let c=0;c<n;c++){const p=paint?paint(r,c)||[]:[];g.cell(x+c*s,y+r*s,s-1.5,s-1.5,p[1]??'',p[0]||'mist',p[2]||'ink',p[3]||Math.min(13,s*.62))}})}
 };
 return g;
}
const scenes=window.paperScenes={};window.visualLessons={};
const widgets=[];
// draw(i,g) paints frame i and returns its caption.
function scene(name,title,last,draw,height){scenes[name]={title,last,height,draw:(i,g)=>draw(i,painter(g.svg))}}
// The captions are listed, one a frame.
function steps(name,title,caps,draw,height){scene(name,title,caps.length-1,(i,g)=>{draw(i,g);return caps[i]},height)}
function widget(name,title,build){widgets.push([name,title,build])}
function lesson(o){
 const s=scenes[o.scene],f=o.frames||[0,1,2,3];
 const art=i=>{const svg=make('svg',{});s.draw(f[i],{svg});const k=Math.min(1,186/(s.height||186));return '<g transform="translate('+(20+160*(1-k))+' 18) scale('+k+')">'+svg.innerHTML+' </g>'};
 const said=f.map(i=>s.draw(i,{svg:make('svg',{})}));
 window.visualLessons[id]={title:o.title||s.title,steps:o.steps||said,question:o.question,options:o.options,correct:o.correct,link:' '+(o.link||''),
  next:o.next,labels:o.next.map(k=>scenes[k]?.title||(widgets.find(w=>w[0]===k)||[])[1]),art};
}
window.READER_VIZ=[(viz,H)=>{
 for(const [name,title,build] of widgets)viz[name]=box=>{
  box.classList.add('demo');box.innerHTML='';
  const el=(t,text,cls)=>{const n=document.createElement(t);if(text!=null)n.textContent=text;if(cls)n.className=cls;box.append(n);return n};
  el('h3',title);
  const tools={box,H,el,
   canvas(h=186,label=title){const svg=make('svg',{viewBox:'0 0 320 '+h,role:'img','aria-label':label});box.append(svg);return {clear(){svg.replaceChildren();return painter(svg)},svg}},
   slider(label,min,max,value,go,step=1){const w=el('label',label+' '),n=document.createElement('input'),b=document.createElement('b');n.type='range';n.min=min;n.max=max;n.step=step;n.value=value;b.textContent=value;w.append(b,n);
    n.oninput=()=>{b.textContent=n.value;go(+n.value)};n.set=v=>{n.value=v;b.textContent=v};return n},
   pick(label,opts,go){const w=el('label',label+' '),n=document.createElement('select');opts.forEach(o=>{const [v,t]=Array.isArray(o)?o:[o,o];n.add(new Option(t,v))});w.append(n);n.onchange=()=>go(n.value);return n},
   row(){return el('div',null,'demo-row')},
   button(text,go,row){const b=document.createElement('button');b.type='button';b.textContent=text;b.onclick=go;(row||box).append(b);return b},
   say(){const o=el('output');o.setAttribute('aria-live','polite');return s=>{o.textContent=s}}};
  build(tools);
 };
 // Pictures inside the text start once the reader is ready and they come near the screen.
 setTimeout(()=>{
  const boxes=[...document.querySelectorAll('.oviz[data-viz]')];
  const start=b=>{if(b.dataset.on)return;b.dataset.on='1';viz[b.dataset.viz]?.(b);for(const e of ['click','mouseover','keydown'])b.addEventListener(e,x=>x.stopPropagation())};
  if(!window.IntersectionObserver)return boxes.forEach(start);
  const see=new IntersectionObserver(list=>list.forEach(e=>{if(e.isIntersecting){see.unobserve(e.target);start(e.target)}}),{rootMargin:'500px'});
  boxes.forEach(b=>see.observe(b));
  document.querySelectorAll('.ofig video').forEach(v=>v.addEventListener('click',e=>e.stopPropagation()));
 },0);
}];
// The shared activities join in, and their list at the top also names the pictures already in the text.
const base=window.inlinePictures,plan=window.LAB_PLAN;
if(plan?.[id])plan[id]=plan[id].filter(l=>!skip.includes(l[0]));
if(base)window.inlinePictures=(H,X,regions,VIZ)=>{
 const bare=Object.fromEntries(Object.entries(X).map(([k,x])=>[k,{...x,viz:null}]));
 base({...H,P:{...H.P,figures:{}}},bare,regions,VIZ);
 const nav=document.querySelector('.picnav'),row=nav?.querySelector('.picnav-row'),pics=[...document.querySelectorAll('.oviz[data-viz]')];
 if(!row)return;
 const cards=[...document.querySelectorAll('.pic')],tabs=[...row.children],all=cards.map((c,j)=>[c,tabs[j]]);
 for(const p of pics){const b=document.createElement('button'),f=p.closest('figure');b.type='button';b.textContent=scenes[p.dataset.viz]?.title||(widgets.find(w=>w[0]===p.dataset.viz)||[])[1];
  b.onclick=()=>f.scrollIntoView({block:'start',behavior:H.reduce?'auto':'smooth'});all.push([f,b])}
 all.sort((a,b)=>a[0].compareDocumentPosition(b[0])&4?-1:1);row.append(...all.map(x=>x[1]));
 nav.querySelector('b').textContent=pics.length+' pictures and '+cards.length+' extra '+(cards.length===1?'thing':'things')+' to try';
};
window.W={painter,scene,steps,widget,lesson,make,col};
})();
