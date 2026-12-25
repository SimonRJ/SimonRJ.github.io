/* This paper uses one letter for several things. So the symbol list of a part shows a letter only
   where its meaning holds: from its start to its end ("-" in the notes), and not where the letter is
   only a piece of a longer name such as B_r. */
(()=>{
'use strict';
const math='[data-tex]',strip=s=>s.replace(/\\q?quad(?![a-zA-Z])|\\[,;:! ]/g,';').replace(/\s+/g,''),simple=/^(?:[a-zA-Z]|\\[a-zA-Z]+)$/;
const valid=(rows,at)=>{const best=new Map();for(const r of rows){const a=r[2]||0,o=best.get(r[0]);if(a<=at&&(!o||a>=(o[2]||0)))best.set(r[0],r)}return[...best.values()].filter(r=>r[1]!=='-')};
const escape=s=>s.replace(/[.*+?^${}()|[\]\\]/g,'\\$&');
const pick=(rows,tex,at)=>{
 let t=strip(tex);const got=[],all=valid(rows,at).map(([s,say])=>[s,say,strip(s)]).sort((a,b)=>b[2].length-a[2].length);
 for(const [s,say,w] of all)if(!simple.test(w)&&t.includes(w)){got.push([s,say]);t=t.split(w).join(' # ')}
 for(const [s,say,w] of all)if(simple.test(w)){
  const low=/^[a-z]$/.test(w)&&!/[rkblsnm]/.test(w);
  for(const m of t.matchAll(new RegExp('(?<![\\\\a-zA-Z])'+escape(w)+'(?![a-zA-Z])','g'))){
   const after=t.slice(m.index+w.length),before=t.slice(0,m.index);
   if(/^(_|'|\^\*|\^\{\*)/.test(after)||low&&/_\{?$/.test(before))continue;
   got.push([s,say]);break}
 }
 return got.slice(0,7);
};
const wrap=S=>{const apply=S.apply;S.apply=(P,body,mark)=>{
 apply(P,body,mark);
 const rows=window.SENTENCE_NOTES?.s||[];
 for(const el of body.querySelectorAll('[data-n]')){
  const inner=[...el.querySelectorAll(math),...(el.matches(math)?[el]:[])],sym=pick(rows,inner.map(m=>m.dataset.tex).join(' ; '),+el.dataset.n);
  for(const id of [el.dataset.r,...inner.map(m=>m.dataset.r)])if(id&&P.x[id])P.x[id].sym=sym;
 }
 P.scope=(list,el)=>valid(list,+(el?.closest?.('[data-n]')?.dataset.n||0));
};return S};
// sentences.js may load before or after this file.
if(window.sentenceNotes)wrap(window.sentenceNotes);
else Object.defineProperty(window,'sentenceNotes',{configurable:true,set(v){Object.defineProperty(window,'sentenceNotes',{value:wrap(v),writable:true,configurable:true})}});
})();
