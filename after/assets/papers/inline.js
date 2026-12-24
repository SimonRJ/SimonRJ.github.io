// Every picture, film and activity belongs to a passage of the paper and opens in the right-hand panel.
// Nothing is placed between the paragraphs, so the paper column holds only the paper.
(() => {
'use strict';
const slug=location.pathname.split('/').pop().replace('.html','');
const words=s=>{const n=document.createElement('div');n.innerHTML=s||'';return n.textContent};
// A menu can only show plain text, so $c_\lambda$ becomes cλ and $n^2$ becomes n² there.
const UP={0:'⁰',1:'¹',2:'²',3:'³',4:'⁴',5:'⁵',6:'⁶',7:'⁷',8:'⁸',9:'⁹','+':'⁺','−':'⁻','-':'⁻','(':'⁽',')':'⁾',a:'ᵃ',b:'ᵇ',d:'ᵈ',i:'ⁱ',j:'ʲ',k:'ᵏ',l:'ˡ',m:'ᵐ',n:'ⁿ',p:'ᵖ',r:'ʳ',s:'ˢ',t:'ᵗ',x:'ˣ',L:'ᴸ',M:'ᴹ',N:'ᴺ',T:'ᵀ'};
const LOW={0:'₀',1:'₁',2:'₂',3:'₃',4:'₄',5:'₅',6:'₆',7:'₇',8:'₈',9:'₉','+':'₊','−':'₋','(':'₍',')':'₎',i:'ᵢ',j:'ⱼ',k:'ₖ',l:'ₗ',m:'ₘ',n:'ₙ',p:'ₚ',r:'ᵣ',s:'ₛ',t:'ₜ',x:'ₓ'};
function flat(n){
 if(n.nodeType===3)return n.data;
 const k=[...n.childNodes].map(flat),up=s=>/^[′*∗]+$/.test(s)?s:[...s].every(c=>UP[c])?[...s].map(c=>UP[c]).join(''):'^'+s;
 const down=s=>[...s].every(c=>LOW[c])?[...s].map(c=>LOW[c]).join(''):s;
 switch(n.localName){
  case 'annotation':return '';
  case 'msub':return k[0]+down(k[1]);
  case 'msup':return k[0]+up(k[1]);
  case 'msubsup':return k[0]+down(k[1])+up(k[2]);
  case 'mfrac':return k[0]+'/'+k[1];
  case 'msqrt':return '√'+k.join('');
  default:return k.join('');
 }
}
window.plainMath=s=>words(s).replace(/\$([^$]+)\$/g,(all,tex)=>{
 try{const n=document.createElement('div');window.katex.render(tex,n,{output:'mathml',throwOnError:true});return flat(n).replace(/[\u200b\u2061]/g,'')}catch{return tex}
});
window.inlinePictures=(H,X,regions,VIZ)=>{
 const P=H.P,info=P.pics||={},id=r=>r.dataset.r,skip=P.skip||[];
 if(P.film)VIZ.film=box=>{const v=document.createElement('video');Object.assign(v,{controls:true,playsInline:true,preload:'none',poster:'../problems/videos/'+P.film+'.jpg',src:'../problems/videos/'+P.film+'.mp4'});v.style.cssText='display:block;width:100%;border-radius:12px;background:#000';box.append(v)};
 // Two pictures can share one passage, so check the paper's own picture list as well.
 const used=new Set(regions.map(r=>X[id(r)]?.viz)),order=new Map(regions.map((r,i)=>[r,i]));
 const block=r=>r.matches('p,li,figure,table,h2,h3,h4,h5,h6,div,tr')&&!r.closest('.ltx_bibliography,.references,#references,.fns')&&!/source|reference|author|front|title|formula/i.test(X[id(r)]?.kind||'')&&X[id(r)]&&!['front','title','authors'].includes(id(r));
 const free=regions.filter(r=>block(r)&&!X[id(r)].viz);
 const count=new Map;for(const r of regions)count.set(id(r),(count.get(id(r))||0)+1);
 function give(near,name){ // The first passage from here on that has no picture and a note of its own.
  const i=order.get(near)??0,open=free.filter(r=>!X[id(r)].viz),r=open.find(r=>order.get(r)>=i&&count.get(id(r))===1)||open.find(r=>order.get(r)>=i)||open.at(-1);
  if(!r)return;
  X[id(r)]={...X[id(r)],viz:name};used.add(name);
 }
 for(const [k,at] of Object.entries(P.figures||{}))if(VIZ[k]&&!used.has(k)){const key=P.visualAliases?.[at]||at;give(regions.find(r=>id(r)===key)||regions[0],k)}
 // Activities go to the section they were written for, or are spread evenly over the text.
 const plan=((window.LAB_PLAN||{})[slug]||[]).filter(l=>window.LABS?.[l[0]]&&!skip.includes(l[0]));
 const heads=[...document.querySelectorAll('#paper :is(h1,h2,h3,h4,.sec,p>b:first-child,p>strong:first-child,.ltx_title_theorem)')];
 function place(at){
  if(!at)return null;
  const key='g-'+at.replace(/§/,'s').replace(/[^\w]+/g,'-').toLowerCase(),hit=regions.find(r=>id(r)===key);if(hit)return hit;
  const lab=at.replace('§',''),h=heads.find(h=>new RegExp('^\\s*(?:§|Section )?'+lab.replace('.','\\.')+'[.\\s]').test(h.textContent))||heads.find(h=>h.textContent.replace(/\s+/g,' ').trim().startsWith(at));
  return h?.closest('[data-r]')||regions.find(r=>h&&h.compareDocumentPosition(r)&4)||null;
 }
 plan.forEach(([key,why,opt,at],i)=>{
  const name='try-'+i;VIZ[name]=box=>window.mountLab(box,key,{...opt});
  info[name]={head:opt?.title||window.LABS[key].title,say:why,lab:true};
  give(place(at)||free[Math.floor((i+.5)*free.length/plan.length)]||regions[0],name);
 });
 // The row above the paper leads to each picture.
 const jobs=new Map;for(const r of regions){const v=X[id(r)]?.viz;if(v&&VIZ[v]&&!jobs.has(v)&&!(v==='film'&&['front','title'].includes(id(r))))jobs.set(v,r)}
 if(!jobs.size)return;
 const nav=document.createElement('nav'),row=document.createElement('div'),top=document.createElement('div'),b=document.createElement('b');
 nav.className='picnav';row.className='picnav-row';top.className='picnav-top';nav.setAttribute('aria-label','Pictures and activities');
 b.textContent=jobs.size+' pictures and activities, shown beside the text';top.append(b);nav.append(top,row);
 for(const [v,r] of jobs){
  let t=v==='film'?'Watch the short film':window.paperScenes?.[v]?.title||window.pictureTitles?.[v]||info[v]?.head||X[id(r)].head;
  t=words(t);if(/^(the )?front page$/i.test(t))t='Watch the one-minute film';
  const n=document.createElement('button');n.type='button';n.className=info[v]?.lab?'try':'';n.textContent=t;H.math(n);n.onclick=()=>H.show(r);row.append(n);
 }
 const spot=document.getElementById('roadmap')||document.querySelector('.tools');(spot?.closest('.roadmap')||spot)?.after(nav);
 document.documentElement.dataset.ready='1';
 fitWide();document.fonts?.ready.then(fitWide);
};
// Long displayed formulas of the published papers shrink to the column, down to 60 percent. Beyond that they scroll.
function fitWide(){
 for(const w of document.querySelectorAll('.published #transcript .wide')){
  w.style.fontSize='';const base=parseFloat(getComputedStyle(w).fontSize);
  for(let k=0,s=1;k<4&&w.scrollWidth>w.clientWidth+1&&s>.6;k++){s=Math.max(.6,s*(w.clientWidth-2)/w.scrollWidth);w.style.fontSize=base*s+'px'}
 }
}
let wait;addEventListener('resize',()=>{clearTimeout(wait);wait=setTimeout(fitWide,150)});
})();
