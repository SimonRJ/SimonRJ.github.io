// A published paper stays exactly as it is. The pictures and activities of this library go in a section of their own below it.
(()=>{
'use strict';
const el=(t,c,s)=>{const n=document.createElement(t);if(c)n.className=c;if(s!=null)n.textContent=s;return n};
window.inlinePictures=(H,X,regions,VIZ)=>{
 const root=document.getElementById('extras'),slug=H.P.id,jobs=[];
 for(const [k,at] of Object.entries(H.P.figures))if(VIZ[k])jobs.push({title:window.paperScenes?.[k]?.title,at,run:b=>{b.classList.add('viz');VIZ[k](b);H.math(b)}});
 for(const [key,why,opt] of (window.LAB_PLAN||{})[slug]||[])if(window.LABS?.[key])jobs.push({title:opt?.title||window.LABS[key].title,why,lab:true,run:b=>window.mountLab(b,key,{...opt,bare:true})});
 root.append(el('h2','','Pictures and activities'),el('p','extras-by','Added by this library. They are not part of the paper. The same pictures also open beside the passages they explain.'));
 const grid=el('div','extras-grid');root.append(grid);
 for(const j of jobs){
  const card=el('div','pic'+(j.lab?' pic-lab':'')),top=el('div','pic-top');top.append(el('span','pic-tag',j.lab?'Try it yourself':'Picture'));card.append(top);
  const box=el('div','pic-box');j.card=card;
  if(j.lab)card.append(el('h4','lab-title',j.title),el('p','pic-why',j.why));
  card.append(box);grid.append(card);
  j.run(box);box.classList.add('on');
  j.title=j.title||box.querySelector('h3')?.textContent;
  if(!j.lab){box.querySelector('h3')?.remove();top.after(el('h4','lab-title',j.title));
   const b=el('button','btn','Show the passage');b.type='button';b.onclick=()=>H.select(j.at);card.append(b)}
 }
 root.hidden=false;
 const nav=el('nav','picnav'),row=el('div','picnav-row'),head=el('div','picnav-top');nav.setAttribute('aria-label','Pictures and activities by this library');
 head.append(el('b','',jobs.filter(j=>!j.lab).length+' pictures and '+jobs.filter(j=>j.lab).length+' extra things to try'));nav.append(head,row);
 for(const j of jobs){const b=el('button',j.lab?'try':'',j.title);b.type='button';b.onclick=()=>j.lab?j.card.scrollIntoView({block:'start',behavior:H.reduce?'auto':'smooth'}):H.select(j.at);row.append(b)}
 document.getElementById('roadmap').after(nav);
 document.documentElement.dataset.ready='1';
};
})();
