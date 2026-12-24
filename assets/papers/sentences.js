// Notes written for one sentence or formula at a time.
// assets/papers/notes/<paper>.js holds them, keyed by the wording they explain, and research/tools/sentence_notes.py builds it.
(()=>{
'use strict';
const SHORT=/(?:\b(?:e\.g|i\.e|cf|resp|vs|etc|Fig|Figs|Eq|Eqs|Thm|Prop|Lem|Cor|Def|Sec|Ch|No|Nos|Vol|vol|pp|p|ed|eds|St|Dr|Mr|al|ca|approx|Conj|Rem|Ex)|\b[A-Z])\.$/;
const ENDS=/[.!?][)’”"\]]*$/,STARTS=/^\s*[(“"‘[]?[A-Z0-9À-Þ]/;
const math='[data-tex]';
function plain(n){
 if(n.nodeType===3)return n.data;
 if(n.nodeType!==1)return '';
 if(n.matches(math))return ' '+n.dataset.tex+' ';
 if(n.matches('svg,script,.ltx_tag_equation'))return '';
 return [...n.childNodes].map(plain).join('');
}
const words=s=>s.replace(/\s+/g,' ').trim();
// The same wording always gives the same key, whichever way the page was made.
function key(s){
 const t=s.normalize('NFKC').toLowerCase().replace(/[^\p{L}\p{N}]+/gu,'');let h=0x811c9dc5;
 for(let i=0;i<t.length;i++)h=Math.imul(h^t.charCodeAt(i),0x01000193)>>>0;
 return h.toString(36)+t.length.toString(36);
}
function groups(box){
 const out=[[]];let open='';
 const cut=()=>{if(out.at(-1).length)out.push([]);open=''};
 for(const n of [...box.childNodes]){
  if(n.nodeType!==3){
   const t=words(plain(n));
   if(open&&t&&!n.matches?.('sup,a.ltx_ref_cite')&&(n.matches(math+',.nb')||STARTS.test(t)))cut();
   out.at(-1).push(n);open=ENDS.test(t)&&!SHORT.test(t)?'end':t?'':open;continue;
  }
  let rest=n.data;
  if(open&&/^\s/.test(rest)&&(STARTS.test(rest)||/^\s+$/.test(rest))){if(STARTS.test(rest))cut();else open='space'}
  else if(open&&rest.trim())open='';
  const re=/[.!?][)’”"\]]*(?=\s)/g;let m,from=0;
  while((m=re.exec(rest))){
   const end=m.index+m[0].length,before=rest.slice(0,end),after=rest.slice(end);
   if(SHORT.test(before)&&!/\b[A-Z]\.$/.test(before)||/(?:^|[\s(])[A-Z]\.$/.test(before))continue;
   if(!STARTS.test(after)&&after.trim())continue;
   out.at(-1).push(document.createTextNode(rest.slice(from,end)));from=end;
   if(after.trim())cut();else open='space';
  }
  if(from<rest.length){out.at(-1).push(document.createTextNode(rest.slice(from)));if(rest.slice(from).trim()&&!ENDS.test(rest.trim()))open=''}
 }
 return out.filter(g=>g.length);
}
const SKIP='.references,#references,.ltx_bibliography,.ltx_bibitem,.csl-entry,.tp-foot,.author,.date,.tp-names,.tp-meta,table:not(.ltx_eqn_table),figure svg';
function blocks(body){
 return [...body.querySelectorAll('p,li,figcaption,dd,blockquote,div.odisplay,.display-math,h2,h3,h4')].filter(b=>!b.closest(SKIP)&&!b.querySelector('p,ul,ol,figure')&&!b.parentElement.closest('.odisplay,.display-math'));
}
function holder(b){ // Statements are often one long run of italics.
 let n=b;
 for(;;){const kids=[...n.childNodes].filter(c=>c.nodeType!==3||c.data.trim());if(kids.length===1&&kids[0].nodeType===1&&kids[0].matches('i,em,span:not([data-tex])')&&!kids[0].dataset.r)n=kids[0];else return n}
}
function apply(P,body,mark){
 const data=window.SENTENCE_NOTES,book=data?.n||{},X=P.x,seen=new Map(),list=[],made=new Set();
 let serial=0;
 // A paper may use one letter for several things. A meaning with a third entry holds from that place in the paper on, until the next one.
 const scope=(rows,at)=>{
  if(!rows.some(r=>r[2]!=null))return rows;
  const best=new Map();
  for(const r of rows){const o=best.get(r[0]),a=r[2]||0,b=o?.[2]||0;if(!o||(b>at?a<b:a<=at&&a>=b))best.set(r[0],r)}
  return [...best.values()];
 };
 if(data){P.symbols=data.s;P.letters=data.l;P.scope=(rows,el)=>scope(rows,+(el?.closest?.('[data-n]')?.dataset.n||0))}
 const symbols=(tex,given)=>{
  const t=tex.replace(/\s+/g,''),got=[];
  for(const [s,say] of scope(data.s,list.length-1)){
   const w=s.replace(/\s+/g,''),simple=/^(?:[a-zA-Z]|\\[a-zA-Z]+)$/.test(w);
   if(simple?new RegExp('(?<![\\\\a-zA-Z])'+w.replace('\\','\\\\')+'(?![a-zA-Z])').test(t):t.includes(w))got.push([s,say]);
  }
  got.sort((a,b)=>b[0].length-a[0].length);
  return got.filter(([s],i)=>!got.slice(0,i).some(([b])=>b.length>4&&b.includes(s)&&s.length>1)).slice(0,6);
 };
 const place=(el,x,id,kind)=>{
  el.dataset.n=list.length-1;
  const tex=[...el.querySelectorAll(math),...(el.matches(math)?[el]:[])].map(m=>m.dataset.tex).join(' ; ');
  const old=X[id]||{},n={kind:x[4]||kind||old.kind||'Sentence',head:x[0],say:x[1],why:x[2]||undefined,sym:symbols(tex)};
  if(x[3]&&x[3]!=='-'){const [v,at]=x[3].split('@');n.viz=v;if(at!=null)n.at=at}
  const more=x[5];if(more){if(more.p)n.say='<p>'+n.say+'</p>'+more.p.map(t=>'<p class="more">'+t+'</p>').join('');n.work=more.w}
  if(old.note)n.note=old.note;
  X[id]=n;made.add(id);
  for(const f of el.querySelectorAll(math+'[data-r]'))X[f.dataset.r]={...n,kind:'Formula',note:undefined};
 };
 const find=(text,at)=>{const k=key(text),c=(seen.get(k)||0)+1;seen.set(k,c);const id=c>1?k+'.'+c:k;list.push({key:id,text:words(text),...at});return book[id]};
 for(const b of blocks(body)){
  const own=b.dataset.r||b.closest('[data-r]')?.dataset.r,up=X[own]||{},where=b.closest('[data-kind]');
  if(b.matches('.odisplay,.display-math')){
   const x=find(plain(b),{type:'formula',id:own,head:up.head,say:up.say,viz:up.viz,kind:up.kind});
   if(x&&own){if(b.dataset.r)place(b,x,own,'Formula')}
   continue;
  }
  const box=holder(b),gs=groups(box);
  const whole=find('block '+plain(b),{type:b.matches('h2,h3,h4')?'heading':'block',id:own,head:up.head,say:up.say,viz:up.viz,kind:up.kind,mine:!!b.dataset.r,n:gs.length});
  if(whole&&b.dataset.r)place(b,whole,b.dataset.r,up.kind);
  if(b.matches('h2,h3,h4'))continue;
  const parts=[];let last=null;
  for(const g of gs){
   const text=g.map(plain).join('');
   if((text.match(/[\p{L}]{2,}/gu)||[]).length<3){ // Too short to stand alone: it belongs to the sentence before it.
    if(last&&text.trim()){last.append(...g);for(const f of g.flatMap(n=>n.nodeType===1?[n,...n.querySelectorAll(math)]:[]))if(f.matches(math)&&f.dataset.r)X[f.dataset.r]={...X[last.dataset.r],kind:'Formula',note:undefined,sym:symbols(f.dataset.tex)}}
    else parts.push(...g);
    continue}
   const inner=g.length===1&&g[0].nodeType===1&&g[0].dataset?.r&&!g[0].matches(math)?g[0]:g.find(n=>n.nodeType===1&&n.dataset?.r&&!n.matches(math));
   const x=find(text,{type:'sentence',id:own,only:gs.length===1});
   if(!x){parts.push(...g);last=null;continue}
   if(inner&&words(inner.textContent).length>.8*words(g.map(n=>n.textContent).join('')).length){place(inner,x,inner.dataset.r);parts.push(...g);continue}
   const span=document.createElement('span'),id='note'+(++serial),lead=g[0].nodeType===3?g[0].data.match(/^\s+/):null;
   if(lead){parts.push(document.createTextNode(' '));g[0].data=g[0].data.slice(lead[0].length)}
   span.append(...g);place(span,x,id,up.kind==='Section'?'Sentence':up.kind&&!/^(Text|Front page|Paper|Block)$/.test(up.kind)?up.kind:'Sentence');
   mark(span,id);parts.push(span);last=span;
  }
  box.replaceChildren(...parts);
  const heads=[...box.querySelectorAll('[data-r]')].filter(e=>!e.matches(math)).map(e=>X[e.dataset.r]?.head).filter(Boolean);
  if(heads.length>1&&heads.length<9&&b.dataset.r&&!up.detail)X[own]={...up,detail:'<ol class="p-steps"><li>'+heads.join('</li><li>')+'</li></ol>'};
 }
 // Link each step to the one before and after it, within its section.
 const steps=[...body.querySelectorAll('[data-r]')].filter(e=>made.has(e.dataset.r)&&!e.matches('h2,h3,h4'));
 steps.forEach((e,i)=>{
  const near=n=>n&&n.closest('section')===e.closest('section')?n.dataset.r:undefined;
  X[e.dataset.r].flow={from:near(steps[i-1]),to:near(steps[i+1])};
 });
 window.sentenceList=list;
 window.sentenceNotes.used=new Set(list.map(l=>l.key));
 window.sentenceNotes.done=!!data?.done;
}
window.sentenceNotes={apply,key};
})();
