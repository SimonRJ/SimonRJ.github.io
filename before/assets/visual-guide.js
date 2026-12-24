// Share the actual reader activities between the sidebar and an enlarged study view.
(() => {
'use strict';
const id=location.pathname.split('/').pop().replace(/\.html$/,'');
const lesson=window.visualLessons[id];
if(!lesson)return;
const $=q=>document.querySelector(q);
const dlg=document.createElement('dialog');
dlg.className='vg';dlg.setAttribute('aria-labelledby','vg-title');
dlg.innerHTML='<header><span>Visual guide</span><select aria-label="Choose an illustration"><option value="">Start with a small example</option></select><button class="vg-close" type="button" aria-label="Close visual guide">×</button></header>'+
 '<div class="vg-scroll"><h2 id="vg-title"></h2><div class="vg-intro"><div class="vg-stage"><svg role="img" viewBox="0 0 360 222"></svg></div>'+
 '<div class="vg-controls"><button class="vg-play" type="button">Play</button><button class="vg-back" type="button" aria-label="Previous step">‹</button><div class="vg-track"></div><button class="vg-next" type="button">Next</button></div>'+
 '<div class="vg-words" aria-live="polite"><p></p><div class="vg-answer"></div></div></div>'+
 '<div class="vg-body" hidden></div><div class="vg-more"></div></div>';
document.body.append(dlg);
const q=s=>dlg.querySelector(s), intro=q('.vg-intro'),body=q('.vg-body'),menu=q('select'),svg=q('svg'),more=q('.vg-more'),scroll=q('.vg-scroll');
const reduced=matchMedia('(prefers-reduced-motion: reduce)');
let at=0, timer, answer, held, placeholder, api, active='', returnTo;
const items=new Map();
function button(text,fn){
 const b=document.createElement('button');b.textContent=text;b.type='button';b.onclick=fn;return b;
}
const trigger=button('Visual guide',()=>openIntro(0));
trigger.className='btn vg-open';
trigger.innerHTML='<svg viewBox="0 0 24 24" width="19" height="19" aria-hidden="true"><circle cx="12" cy="12" r="10" fill="currentColor"/><path d="M10 7.5v9l7-4.5Z" fill="white"/></svg>Visual guide';
$('#start').after(trigger);
function restore(){
 if(held&&placeholder?.isConnected)placeholder.replaceWith(held);
 held=placeholder=null;
}
function show(){
 if(!dlg.open){returnTo=document.activeElement;dlg.showModal()}
 document.documentElement.classList.add('vg-lock');
 scroll.scrollTop=0;
}
function close(){
 pause();restore();document.documentElement.classList.remove('vg-lock');
 dlg.close();if(returnTo?.isConnected)returnTo.focus({preventScroll:true});
}
q('.vg-close').onclick=close;
dlg.oncancel=e=>{e.preventDefault();close()};
dlg.addEventListener('click',e=>{if(e.target===dlg)close()});
dlg.addEventListener('keydown',e=>{
 e.stopPropagation();
 if(active||e.target===menu)return;
 if(['ArrowLeft','ArrowRight'].includes(e.key)){e.preventDefault();go(at+(e.key==='ArrowRight'?1:-1))}
});
function pause(){clearTimeout(timer);timer=0;q('.vg-play').textContent=at===3?'Replay':'Play'}
document.addEventListener('visibilitychange',()=>{if(document.hidden)pause()});
let previous;
function paint(index){
 const old=new Map([...svg.querySelectorAll('[data-piece]')].map(n=>[n.dataset.piece,n.getAttribute('transform')]));
 svg.innerHTML=lesson.art(index);
 svg.setAttribute('aria-label',lesson.steps[index]);
 const from=previous;previous=index;
 if(reduced.matches||!svg.animate)return;
 for(const n of svg.querySelectorAll('[data-piece]')){
  const a=old.get(n.dataset.piece),b=n.getAttribute('transform');
  if(a&&a!==b){
   const xy=s=>s.match(/-?[0-9.]+/g).map(Number);
   const [x,y]=xy(a),[u,v]=xy(b);
   // The runners follow the track, including the long arc taken by B.
   if(id==='other-08'&&from!=null){
    const sec=[0,10,15,20],k=+n.dataset.piece;
    const frames=Array.from({length:49},(_,j)=>{
     const t=j/48, angle=k*(sec[from]*(1-t)+sec[index]*t)*Math.PI/30;
     const shift=(k===1?-34:34)*(from===0?Math.max(0,1-6*t):index===0?Math.max(0,6*t-5):0);
     return {transform:'translate('+(131+79*Math.sin(angle)+shift)+'px,'+(109-79*Math.cos(angle))+'px)'};
    });
    n.animate(frames,{duration:1100,easing:'ease-in-out'});
   }else n.animate([{transform:'translate('+x+'px,'+y+'px)'},{transform:'translate('+u+'px,'+v+'px)'}],{duration:540,easing:'cubic-bezier(.2,.7,.3,1)'});
  }
 }
 for(const n of svg.querySelectorAll('path:not([stroke-dasharray="6 5"])')){
  if(n.getAttribute('fill')!=='none'||n.getAttribute('stroke-dasharray'))continue;
  const len=n.getTotalLength();
  n.animate([{strokeDasharray:len,strokeDashoffset:len},{strokeDasharray:len,strokeDashoffset:0}],{duration:460,easing:'ease-out'});
 }
 if(id==='other-06')for(const tile of svg.querySelectorAll('rect[fill="#c4efe1"]')){
  tile.style.transformBox='fill-box';tile.style.transformOrigin='center bottom';
  tile.animate([{transform:'scaleY(.1)'},{transform:'scaleY(1)'}],{duration:480,easing:'ease-out'})
 }
 if(id==='other-13'&&index===3)svg.querySelectorAll('ellipse').forEach((e,j)=>{
  e.animate([{opacity:0},{opacity:1}],{duration:380,delay:140*j,fill:'backwards'})
 });
 if(!old.size)svg.animate([{opacity:.55,transform:'translateY(5px)'},{opacity:1,transform:'none'}],{duration:300})
}
function related(){
 more.replaceChildren();
 if(!api||(!active&&at!==3))return;
 const label=document.createElement('h3');label.textContent='Explore the paper';more.append(label);
 for(const key of lesson.next){
  if(key===active||!items.has(key))continue;
  const b=button(lesson.labels[lesson.next.indexOf(key)]+'  →',()=>watch(key));more.append(b);
 }
 if(active)more.append(button('Back to the opening example',()=>openIntro(at)));
}
function draw(){
 paint(at);
 q('.vg-words p').textContent=lesson.steps[at];
 q('.vg-back').disabled=at===0;
 q('.vg-next').textContent=['Next','Next','Reveal','Restart'][at];
 q('.vg-play').textContent=timer?'Pause':at===3?'Replay':'Play';
 [...q('.vg-track').children].forEach((b,j)=>b.setAttribute('aria-current',j===at?'step':'false'));
 const a=q('.vg-answer');a.replaceChildren();
 if(at===2){
  const title=document.createElement('strong');title.textContent=lesson.question;a.append(title);
  lesson.options.forEach((s,j)=>a.append(button(s,()=>{answer=j;go(3);q('.vg-next').focus({preventScroll:true})})));
 }else if(at===3){
  const result=document.createElement('strong');
  result.textContent=(answer==null?'Answer':answer===lesson.correct?'Correct':'Check your prediction')+' · '+lesson.options[lesson.correct];
  a.append(result,document.createTextNode(lesson.link));
 }
 related();
}
for(let j=0;j<4;j++){
 const b=button(String(j+1),()=>go(j));b.setAttribute('aria-label','Step '+(j+1)+' of 4');q('.vg-track').append(b)
}
function go(j){
 pause();at=Math.max(0,Math.min(j,3));if(at<3)answer=null;draw()
}
q('.vg-back').onclick=()=>go(at-1);
q('.vg-next').onclick=()=>go((at+1)%4);
q('.vg-play').onclick=()=>{
 if(timer)return pause();
 if(at===3)go(0);
 const tick=()=>{
  timer=setTimeout(()=>{
   timer=0;go(at+1);
   if(at<2)tick(); // Give the reader time to predict the answer.
  },Math.max(4600,lesson.steps[at].split(' ').length*325));
  q('.vg-play').textContent='Pause'
 };
 tick()
};
function openIntro(j){
 restore();active=menu.value='';intro.hidden=false;body.hidden=true;
 q('h2').textContent=lesson.title;show();go(j)
}
function expand(v,key){
 pause();active=menu.value=key;intro.hidden=true;body.hidden=false;
 const item=items.get(key);q('h2').textContent=item.title;
 placeholder=document.createComment('enlarged illustration');v.replaceWith(placeholder);held=v;
 const back=button('Read this passage',()=>{close();api.reveal()});
 back.className='vg-read';
 const row=document.createElement('div');row.className='vg-switch';
 const prev=button('‹ Previous',()=>watch(menu.options[menu.selectedIndex-1].value));
 const next=button('Next ›',()=>watch(menu.options[menu.selectedIndex+1].value));
 prev.disabled=menu.selectedIndex<=1;next.disabled=menu.selectedIndex===menu.options.length-1;
 row.append(prev,back,next);
 const explanation=document.createElement('details'),summary=document.createElement('summary');
 summary.textContent='How this fits the paper';
 explanation.append(summary,$('#panelIn .p-say').cloneNode(true));
 body.replaceChildren(v,row,explanation);related();show();
}
function watch(key){
 restore();
 const item=items.get(key);
 api.select(item.id,key);
 const v=$('#panelIn #viz');
 if(v)expand(v,key);else close()
}
menu.onchange=()=>menu.value?watch(menu.value):openIntro(0);
window.visualGuide={
 init(h,select,reveal){
  api={select,reveal};
  for(const [id,x] of Object.entries(h.P.x)){
   if(!x?.viz||items.has(x.viz)||!h.VIZ[x.viz])continue;
   const t=document.createElement('div');t.innerHTML=x.head;h.math(t);t.querySelectorAll('.katex-mathml').forEach(n=>n.remove());
   const title=lesson.labels[lesson.next.indexOf(x.viz)]||window.paperScenes?.[x.viz]?.title||t.textContent.replace(/\$/g,'');
   items.set(x.viz,{id,title});menu.add(new Option(title,x.viz))
  }
  menu.options[0].textContent='Introduction + '+items.size+' illustrations';
  const preview=button('',()=>openIntro(0));preview.className='vg-preview';
  preview.innerHTML='<svg viewBox="0 0 360 222" aria-hidden="true">'+lesson.art(1)+'</svg><span>Start with a picture</span><strong></strong>';
  preview.lastChild.textContent=lesson.title;
  if(!$('#panelIn #viz')&&!document.body.classList.contains('has-sel'))$('#panelIn').prepend(preview);
 },
 decorate(v,key){
  if(!items.has(key))return;
  const bar=document.createElement('div');bar.className='vg-bar';
  bar.append(button('Visual guide',()=>openIntro(0)),button('Enlarge ↗',()=>expand(v,key)));v.before(bar)
 },
 beforeRender(){if(held)close()}
};
})();
