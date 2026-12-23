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
}];
// The paper column keeps to text and formulas. Pictures, the film and the shared activities
// belong to passages and open in the right-hand panel when a reader hovers or taps.
const plan=(window.LAB_PLAN?.[id]||[]).filter(l=>!skip.includes(l[0]));
window.inlinePictures=(H,X,regions,VIZ)=>{
 const P=H.P,info=P.pics||={};
 VIZ.film=box=>{const v=document.createElement('video');Object.assign(v,{controls:true,playsInline:true,preload:'none',poster:'../problems/videos/'+P.film+'.jpg',src:'../problems/videos/'+P.film+'.mp4'});v.style.cssText='display:block;width:100%;border-radius:12px;background:#000';box.append(v)};
 // Spread the activities over passages that have no picture yet.
 const free=regions.filter(r=>/^[pts]\d+$/.test(r.dataset.r)&&!X[r.dataset.r]?.viz),jobs=[];
 plan.filter(l=>window.LABS?.[l[0]]).forEach(([key,why,opt],i,all)=>{
  const r=free[Math.floor((i+.5)*free.length/all.length)];if(!r)return;
  const name='try-'+i;VIZ[name]=box=>window.mountLab(box,key,{...opt});
  X[r.dataset.r].viz=name;info[name]={head:opt?.title||window.LABS[key].title,say:why,lab:true};
 });
 for(const r of regions){const v=X[r.dataset.r]?.viz;if(v&&VIZ[v]&&!jobs.some(j=>j[0]===v)&&!['front','title'].includes(r.dataset.r))jobs.push([v,r.dataset.r])}
 const nav=document.createElement('nav'),row=document.createElement('div');nav.className='picnav';row.className='picnav-row';nav.setAttribute('aria-label','Pictures and activities');
 nav.innerHTML='<div class="picnav-top"><b>'+jobs.length+' pictures and activities, shown beside the text</b></div>';nav.append(row);
 for(const [v,at] of jobs){const b=document.createElement('button');b.type='button';b.className=info[v]?.lab?'try':'';b.textContent=v==='film'?'Watch the short film':(scenes[v]?.title||(widgets.find(w=>w[0]===v)||[])[1]||info[v]?.head||v).replace(/\$/g,'');b.onclick=()=>H.select(at);row.append(b)}
 document.querySelector('.progress')?.before(nav);
};
window.W={painter,scene,steps,widget,lesson,make,col};
})();
