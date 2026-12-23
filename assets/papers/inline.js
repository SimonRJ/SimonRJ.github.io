// Put every picture and activity on the page, next to the passage it explains.
(() => {
'use strict';
const slug=location.pathname.split('/').pop().replace('.html','');
const el=(t,c,s)=>{const n=document.createElement(t);if(c)n.className=c;if(s!=null)n.textContent=s;return n};
const strip=s=>{const n=document.createElement('div');n.innerHTML=s||'';return n.textContent};
window.inlinePictures=(H,X,regions,VIZ)=>{
 const paper=document.getElementById('paper'),root=document.getElementById('transcript')||paper;
 const guide=/Reading guide/.test(document.querySelector('.crumb')?.textContent||'');
 // Climb out of tables, lists and statements so a card never splits one of them.
 function after(node){
  let b=node.closest('p,table,figure,ul,ol,pre,h1,h2,h3,h4,h5,h6')||node;
  for(let up;(up=b.parentElement?.closest('table,ul,ol,dl,figure,p,.ltx_theorem,.thm,.statement,.ltx_eqn_table'))&&root.contains(up)&&up!==root;)b=up;
  if(b===root||b.matches('section,article,[data-r]:has(p)')&&b.contains(node)&&b===node){const inner=[...b.querySelectorAll('p,h2,h3,h4')].find(n=>!n.closest('.pic'));if(inner&&inner!==b)return after(inner)}
  const next=b.nextElementSibling;
  if(/^H\d$/.test(b.tagName)&&next&&!next.matches('.pic,section'))b=next;
  // Never cut a sentence in two: move on while the next block carries it further.
  for(let k=0;k<8;k++){
   const n=b.nextElementSibling;if(!n||n.matches('.pic,section,h1,h2,h3,h4,h5,h6'))break;
   const now=b.textContent.trim(),then=n.textContent.trim();
   if(/^abstract\W*$/i.test(now)||/[,:;–]$/.test(now)||/^[a-z,.;)]/.test(then)&&!n.matches('.ltx_theorem,ul,ol,figure')||b.matches('p')&&now&&!/[.!?)”"’□]$/.test(now)&&!b.lastElementChild?.matches('.display-math,.katex-display'))b=n;else break;
  }
  return b;
 }
 const isHead=n=>!/^(references|bibliography|acknowledg|footnotes|contents|statements and)/i.test(n.textContent.trim());
 let heads=[...root.querySelectorAll('h2,h3')].filter(n=>isHead(n)&&!n.closest('.pic,.ltx_theorem,.ltx_bibliography,.ltx_abstract'));
 if(heads.length<3)heads=[...root.querySelectorAll('p,h2,h3,h4')].filter(n=>/^\s*\d+(\.\d+)?\s+\S|./.test(n.textContent)&&!n.closest('.pic,table,li,.ltx_bibliography,.ltx_abstract'));
 function place(at,i,n){
  if(at){
   const id='g-'+at.replace(/§/,'s').replace(/[^\w]+/g,'-').toLowerCase(),hit=regions.find(r=>r.dataset.r===id);
   if(hit)return hit;
   const lab=at.replace('§',''),own=[...root.querySelectorAll('h2,h3,h4,.sec,p>b:first-child,p>strong:first-child')].find(h=>new RegExp('^\\s*(?:§|Section )?'+lab.replace('.','\\.')+'[.\\s]').test(h.textContent));
   if(own)return own;
   const th=[...root.querySelectorAll('.ltx_title_theorem,h6')].find(h=>h.textContent.replace(/\s+/g,' ').trim().startsWith(at));
   if(th)return th;
  }
  return heads[Math.min(heads.length-1,Math.floor((i+.5)*heads.length/n))]||root;
 }
 const jobs=[],seen=new Set;
 const draw=k=>b=>{b.classList.add('viz');VIZ[k](b);H.math(b)};
 const name=(k,head)=>{const s=window.paperScenes?.[k]?.title||strip(head);return /^(the )?front page$/i.test(s)?'Watch the one-minute film':s};
 for(const r of regions){
  if(r.closest('.pic')||!paper.contains(r))continue;
  const x=X[r.dataset.r];if(!x?.viz||!VIZ[x.viz]||seen.has(x.viz))continue;
  seen.add(x.viz);jobs.push({node:r,title:name(x.viz,x.head),run:draw(x.viz)});
 }
 // Two pictures can share one passage, so check the paper's own picture list as well.
 for(const [k,at] of Object.entries(H.P.figures||{})){
  if(seen.has(k)||!VIZ[k])continue;
  const id=H.P.visualAliases?.[at]||at,r=regions.find(n=>n.dataset.r===id);
  if(r){seen.add(k);jobs.push({node:r,title:name(k,X[at]?.head),run:draw(k)})}
 }
 const plan=(window.LAB_PLAN||{})[slug]||[];
 plan.forEach(([key,why,opt,at],i)=>{if(window.LABS?.[key])jobs.push({node:place(at,i,plan.length),title:opt?.title||window.LABS[key].title,why,lab:true,run:b=>window.mountLab(b,key,{...opt,bare:true})})});
 if(!jobs.length)return;
 const wake=new Map,eye=window.IntersectionObserver?new IntersectionObserver(es=>es.forEach(e=>{if(e.isIntersecting){eye.unobserve(e.target);wake.get(e.target)?.();wake.delete(e.target)}}),{rootMargin:'700px'}):null;
 const last=new Map;
 for(const j of jobs){
  const card=el('aside','pic'+(j.lab?' pic-lab':''));card.setAttribute('aria-label',(j.lab?'Activity: ':'Picture: ')+j.title);
  const top=el('div','pic-top');top.append(el('span','pic-tag',j.lab?'Try it yourself':'Picture'),el('span','pic-by',guide?'':'Added by this library. Not part of the paper.'));card.append(top);
  card.append(el('h4','lab-title',j.title));if(j.why)card.append(el('p','pic-why',j.why));
  const box=el('div','pic-box');card.append(box);j.card=card;
  // Taps inside a card must not select the paper behind it.
  for(const t of ['click','mouseover','keydown','pointerover'])card.addEventListener(t,e=>e.stopPropagation());
  const spot=after(j.node),prev=last.get(spot)||spot;prev.after(card);last.set(spot,card);
  const go=()=>{try{j.run(box);box.classList.add('on')}catch(e){console.error(e);card.remove()}};
  if(eye){wake.set(card,go);eye.observe(card)}else go();
 }
 jobs.sort((a,b)=>a.card.compareDocumentPosition(b.card)&4?-1:1);
 const nav=el('nav','picnav');nav.setAttribute('aria-label','Pictures and activities');
 const labs=jobs.filter(j=>j.lab).length,n=jobs.length-labs;
 const head=el('div','picnav-top');head.append(el('b','',[n?n+(n===1?' picture':' pictures'):'',labs?labs+' things to try':''].filter(Boolean).join(' and ')));
 const tog=el('button','btn');tog.type='button';head.append(tog);nav.append(head);
 const row=el('div','picnav-row');nav.append(row);
 jobs.forEach(j=>{const b=el('button',j.lab?'try':'',j.title);b.type='button';b.onclick=()=>{show(true);j.card.scrollIntoView({block:'start',behavior:H.reduce?'auto':'smooth'})};row.append(b)});
 function show(on){document.body.classList.toggle('no-pics',!on);tog.textContent=on?'Hide pictures':'Show pictures';tog.setAttribute('aria-pressed',!on);try{localStorage.setItem('reader-pics',on?'1':'0')}catch{}}
 tog.onclick=()=>show(document.body.classList.contains('no-pics'));
 let start=true;try{start=localStorage.getItem('reader-pics')!=='0'}catch{}show(start);
 const spot=document.getElementById('roadmap')||document.querySelector('.tools');(spot?.closest('.roadmap')||spot)?.after(nav);
 H.math(row);
};
})();
