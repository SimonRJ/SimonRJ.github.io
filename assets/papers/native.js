// Render source text in the same document as the OPAC reader.
(async function(){
'use strict';
const edition=document.getElementById('edition');
const P=window.PAPER=edition?window.PAPER:JSON.parse(document.getElementById('paper-data').textContent);
function startReader(){
 const reader=document.createElement('script');reader.src='../assets/reader.js?v=09b6db9c46';document.head.append(reader);
}
if(edition && new URLSearchParams(location.search).get('edition')==='guide'){
 edition.textContent='Original paper';edition.href=location.pathname;
 document.getElementById('figures').remove();
 return startReader();
}
const scenes=window.paperScenes;
  const palette={ink:'#192c43',teal:'#007769',purple:'#6947ae',gold:'#b95b0a',red:'#b53e4b',
    muted:'#506479',mist:'#e9eef3',mint:'#c6eae0',sand:'#fae7b9',line:'#aebec8',white:'#ffffff',none:'none'};
  const colour=c=>palette[c]||c;
  const ns='http://www.w3.org/2000/svg';
  function painter(svg) {
    function add(type, attrs) {
      const n=document.createElementNS(ns,type);
      for(const [k,v] of Object.entries(attrs)) n.setAttribute(k,String(v));
      svg.appendChild(n);
      return n;
    }
    function line(x1,y1,x2,y2,c='line',w=2,dash=false) {
      return add('line',{x1,y1,x2,y2,stroke:colour(c),'stroke-width':w,'stroke-linecap':'round','stroke-dasharray':dash?'4 4':'none'});
    }
    return {
      line,
      arrow(x,y,u,v,c='teal',w=2) {
        const a=Math.atan2(v-y,u-x),h=Math.min(8,Math.hypot(v-y,u-x)*.4);
        line(x,y,u,v,c,w);
        for (const b of [a+.54,a-.54]) line(u,v,u-h*Math.cos(b),v-h*Math.sin(b),c,w);
      },
      circle(cx,cy,r,fill='teal',edge='none',w=1.5) {
        return add('circle',{cx,cy,r,fill:colour(fill),stroke:colour(edge),'stroke-width':w});
      },
      rect(x,y,width,height,fill='mist',edge='none',rx=4) {
        return add('rect',{x,y,width,height,fill:colour(fill),stroke:colour(edge),rx});
      },
      path(d,edge='teal',w=2,fill='none') {
        return add('path',{d,stroke:colour(edge),'stroke-width':w,fill:colour(fill),'stroke-linejoin':'round','stroke-linecap':'round'});
      },
      text(x,y,s,c='ink',size=13,anchor='middle') {
        const n=add('text',{x,y,'font-size':size,'text-anchor':anchor,'dominant-baseline':'central',fill:colour(c)});
        n.textContent=s;
        return n;
      }
    };
  }
  function canvas(scene) {
    const svg=document.createElementNS(ns,'svg');
    svg.setAttribute('viewBox','0 0 320 '+(scene.height||186));
    svg.setAttribute('role','img');
    svg.setAttribute('aria-label',scene.title);
    return svg;
  }
  function fit(svg) {
    // A few long integer and formula labels need to be fitted between the margins.
    for(const t of svg.querySelectorAll('text')) {
      const x=Number(t.getAttribute('x')), anchor=t.getAttribute('text-anchor');
      const room=(anchor==='start'?320-x:anchor==='end'?x:2*Math.min(x,320-x))-3;
      if(room>12 && t.getComputedTextLength && t.getComputedTextLength()>room) {
        t.setAttribute('textLength',String(room));
        t.setAttribute('lengthAdjust','spacingAndGlyphs');
      }
    }
  }
  function mount(box,scene,start) {
    box.classList.add('demo','motion');
    box.innerHTML='<h3></h3><div class="frames"><button type="button" class="run">Play</button>'+
      '<button type="button" aria-label="Previous frame">‹</button><input type="range" min="0" step="1" aria-label="Animation frame">'+
      '<button type="button" aria-label="Next frame">›</button><span></span></div><output aria-live="off"></output>';
    box.firstChild.textContent=scene.title;
    const svg=canvas(scene),g=Object.assign(painter(svg),{svg}),bar=box.querySelector('.frames');
    const speed=document.createElement('select');
    speed.setAttribute('aria-label','Playback speed');
    for (const rate of [0.5,1,1.5,2])speed.add(new Option(rate+'×',rate,false,rate===1));
    const speedLabel=document.createElement('label');speedLabel.append('Playback speed ',speed);
    box.append(speedLabel);
    speed.onchange=()=>{if(timer){stop();play.click()}};
    bar.before(svg);
    const [play,back,slider,forward,count]=bar.children, out=box.querySelector('output');
    let timer=0, at=0;
    const last=scene.last;
    slider.max=last;
    function stop() {
      clearInterval(timer);
      timer=0;
      play.textContent=at===last?'Replay':'Play';
    }
    function draw(frame) {
      at=Math.max(0,Math.min(frame,last));
      const before=[...svg.children];
      svg.replaceChildren();
      out.textContent=scene.draw(at,g);
      window.smoothSvg?.(svg,before);
      svg.setAttribute('aria-label',scene.title+'. '+out.textContent);
      out.setAttribute('aria-live',timer?'off':'polite');
      fit(svg);
      slider.value=at;
      count.textContent=(at+1)+' / '+(last+1);
      slider.setAttribute('aria-valuetext','Frame '+(at+1)+' of '+(last+1));
      back.disabled=at===0;
      forward.disabled=at===last;
      if (at===last || !timer) stop();
    }
    function move(frame) {stop();draw(frame)}
    back.onclick=()=>move(at-1);
    forward.onclick=()=>move(at+1);
    slider.oninput=()=>move(+slider.value);
    play.onclick=()=>{
      if (timer) return stop();
      if (at===last) draw(0);
      play.textContent='Pause';
      const delay=matchMedia('(prefers-reduced-motion: reduce)').matches?1800:
        last>150?130:last>40?460:last>12?880:1550;
      timer=setInterval(()=>{
        if (!box.isConnected||document.hidden||(!box.closest('dialog')&&document.body.classList.contains('sheet-min'))) return stop();
        draw(at+1);
      },delay/Number(speed.value));
    };
    box.addEventListener('keydown',e=>{
      if(e.target===slider||e.target===speed) return;
      if(e.key==='ArrowLeft'||e.key==='ArrowRight'){
        e.preventDefault();e.stopPropagation();move(at+(e.key==='ArrowRight'?1:-1));
      }
    });
    draw(+start||0);
  }

  if(!edition)window.READER_VIZ=[...((P.guide||P.written||P.pictures)&&window.READER_VIZ||[]),(viz,H)=>{
    viz.example=box=>{box.classList.add('demo');window.paperExample(box)};
    Object.entries(scenes).forEach(([name,scene])=>{viz[name]=(box,at)=>mount(box,scene,at)});
  }];

// Set the front matter as a printed title page: title, one line of names, then the abstract.
// Grants, addresses and dates go into small footnotes below it, as in the PDF.
function titlePage(body){
 const h1=body.querySelector('h1'),box=body.querySelector('.ltx_authors');
 h1?.matches('.title')&&h1.querySelectorAll('br').forEach(b=>b.replaceWith(' '));
 if(!h1||!box)return;
 h1.classList.add('tp-title');box.classList.add('tp-authors');
 const make=(cls,...kids)=>{const n=document.createElement('div');n.className=cls;n.append(...kids);return n};
 const creators=[...box.querySelectorAll('.ltx_creator')];
 if(!creators.length){
  // Local editions: names on the first line, journal details below.
  const nodes=[...box.childNodes],cut=nodes.findIndex(n=>n.nodeName==='BR');
  if(cut>0)box.replaceChildren(make('tp-names',...nodes.slice(0,cut)),make('tp-meta',...nodes.slice(cut+1)));
  else box.replaceChildren(make('tp-names',...nodes));
  return;
 }
 const trim=n=>{ // Remove the converter's labels and the space around the text.
  n.querySelectorAll('.ltx_contact_name,.ltx_note_name').forEach(x=>x.remove());
  while(n.firstChild?.nodeType===3&&!n.firstChild.data.trim())n.firstChild.remove();
  while(n.lastChild?.nodeType===3&&!n.lastChild.data.trim())n.lastChild.remove();
  return n;
 };
 const text=n=>n.textContent.replace(/\s+/g,' ').trim(),foot=make('tp-foot'),names=make('tp-names'),places=make('tp-places'),mails=make('tp-places');
 // Papers with labelled affiliations print them under the names. The AMS style prints addresses as notes.
 const labels=[...box.querySelectorAll('.ltx_contact_name')].map(text);
 const under=!!box.querySelector('.ltx_role_affiliation')||labels.includes('Email:');
 for(const n of body.querySelectorAll('.ltx_pubnotes')){
  for(const note of n.querySelectorAll('.ltx_pubnote')){
   const label=note.matches('.ltx_role_thanks')?'':note.querySelector('.ltx_note_name')?.textContent.trim()||'';
   foot.append(make('',...(label?[label+' ']:[]),...trim(note).childNodes));
  }
  n.remove();
 }
 const found=[],people=creators.map(c=>{
  const own=[];
  for(const holder of c.querySelectorAll('.ltx_author_notes_content,.ltx_author_notes:not(:has(.ltx_author_notes_content))'))for(const n of [...holder.childNodes]){
   if(n.nodeType===3&&!n.data.trim())continue;
   const el=n.nodeType===3?make('',n.data.trim()):make('',...trim(n).childNodes);
   if(n.nodeType===1&&n.matches('.ltx_role_email')){own.push([el,'mail']);continue}
   if(!text(el))continue;
   const known=under&&found.find(f=>text(f.el)===text(el)),place=known||{el,by:0};
   if(!known)found.push(place);
   place.by++;own.push([place,'place']);
  }
  return {name:c.querySelector('.ltx_personname'),own};
 });
 // Number the affiliations only when authors share them or have several.
 const pointer=f=>/^ORCID|footnote$/i.test(text(f.el)),places1=found.filter(f=>!pointer(f)),mark1=f=>places1.indexOf(f)+1;
 const numbered=under&&people.length>1&&places1.length>1&&(found.some(f=>f.by>1)||people.some(p=>p.own.filter(o=>o[1]==='place').length>1));
 people.forEach((p,i)=>{
  if(i){
   const gap=creators[i].previousElementSibling,sep=gap?.matches('.ltx_author_before')?gap.textContent.trim():'';
   names.append(sep===','||!sep?' ':' '+sep+' ');
  }
  const who=document.createElement('span');who.className='tp-name';who.append(...p.name.childNodes);
  if(who.lastChild?.nodeType===3)who.lastChild.data=who.lastChild.data.trimEnd();
  if(numbered){const sup=document.createElement('sup');sup.textContent=p.own.filter(o=>o[1]==='place').map(o=>mark1(o[0])).filter(Boolean).sort().join(',');who.append(sup)}
  const next=creators[i+1]?.previousElementSibling,join=next?.matches('.ltx_author_before')?next.textContent.trim():'';
  if(i<people.length-1&&(join===','||!join))who.append(',');
  names.append(who);
 });
 if(under){
  found.forEach(f=>{if(numbered&&mark1(f)){const sup=document.createElement('sup');sup.textContent=mark1(f);f.el.prepend(sup)}places.append(f.el)});
  for(const p of people)for(const [el,kind] of p.own)if(kind==='mail')mails.append(el);
 }
 const dates=[...body.querySelectorAll('.ltx_dates')];
 for(const d of dates)if(/Date:/.test(d.textContent)){foot.prepend(make('',text(d).replace(/^\((.*)\)$/,'$1')));d.remove()}
 if(!under){
  const seen=new Set();
  for(const p of people)for(const [o,kind] of p.own){
   const el=kind==='mail'?o:o.el;if(seen.has(el))continue;seen.add(el);
   if(kind==='mail'){el.prepend('Email address: ');el.className='tp-mail'}else el.className='tp-address';
   foot.append(el);
  }
 }
 box.replaceChildren(names,...[places,mails].filter(n=>n.childNodes.length));
 for(const d of dates)if(d.isConnected||body.contains(d)){d.classList.add('tp-date');box.after(d)}
 if(!foot.childNodes.length)return;
 let after=body.querySelector('.ltx_abstract')||[...body.querySelectorAll('.ltx_para')].slice(0,2).find(p=>/^Abstract/.test(text(p)))||box;
 while(after.nextElementSibling?.matches('.ltx_keywords,.ltx_classification'))after=after.nextElementSibling;
 foot.setAttribute('role','note');after.after(foot);
}
const sheet=document.querySelector('#paper');let body=document.querySelector('#transcript');
if(edition){
 P.source=edition.dataset.source;P.redirect={};P.figures={};
 P.x.authors=P.x.author;
 sheet.innerHTML='<p class="copynote">Original paper from <a rel="noopener">arXiv</a>. Select a passage or formula for the site’s commentary.</p><p id="loading" role="status">Preparing the paper…</p><div id="transcript"></div>';
 sheet.querySelector('a').href=P.source;
 body=sheet.querySelector('#transcript');
}
const loading=document.querySelector('#loading');
try {
 if(P.source){
  const cleared = new Set(["https://arxiv.org/html/2209.12239v1","https://arxiv.org/html/2210.14839v2","https://arxiv.org/html/2506.11837v2","https://arxiv.org/html/2101.11078v1","https://arxiv.org/html/2612.15646v1","https://arxiv.org/html/2610.10545v1","https://arxiv.org/html/2609.02604v2","https://arxiv.org/html/1408.5108v1","https://arxiv.org/html/2602.07751v1","https://arxiv.org/html/2611.37753v1","https://arxiv.org/html/2101.07245v3","https://arxiv.org/html/2612.19833v1","https://arxiv.org/html/2610.28186v1","https://arxiv.org/html/2610.28780v1","https://arxiv.org/html/2403.05674v3","https://arxiv.org/html/2304.03039v3"]);
  if(!cleared.has(P.source)) throw Error('Use the original source link for this edition.');
  const response=await fetch(P.source,{credentials:'omit',signal:AbortSignal.timeout(45000)});
  if(!response.ok)throw Error(response.status);
  // LaTeXML places mathematical diagram labels inside SVG foreignObject.
  // Extract text and TeX only. Never allow external foreignObject markup.
  const input=document.createElement('template'), labels=[];
  input.innerHTML=await response.text();
  // LaTeXML assigned the full line width to every cell in Hikita's tableaux.
  // Use the source cell width (15pt) and preserve the row and column positions.
  if(P.id==='stanley-21')for(const row of input.content.querySelectorAll('.ltx_tikzmatrix_row')){
   [...row.querySelectorAll('.ltx_tikzmatrix_col')].forEach((col,j)=>{
    const box=col.querySelector('foreignObject');
    if(!box||Number(box.getAttribute('width'))<600)return;
    box.setAttribute('width','20');
    col.setAttribute('transform','matrix(1 0 0 -1 '+(20*j)+' 0) translate(0,-0.55)');
   });
  }
  for(const node of input.content.querySelectorAll('svg foreignObject')){
   const marker=document.createElementNS(ns,'g');
   marker.setAttribute('id','diagram-label-'+labels.length);
   const parts=[];
   function collect(n){
    if(n.nodeType===3)parts.push({text:n.textContent});
    else if(n.localName==='math')parts.push({tex:n.getAttribute('alttext')||n.getAttribute('tex'),text:n.textContent});
    else for(const child of n.childNodes)collect(child);
   }
   collect(node);
   labels.push({parts,attrs:['width','height','x','y','transform'].map(k=>[k,node.getAttribute(k)])});
   node.replaceWith(marker);
  }
  for(const path of input.content.querySelectorAll('svg [style]')){
   for(const key of ['fill','stroke']){
    const value=path.style.getPropertyValue(key);
    if(/^(none|#[0-9a-f]{3,8})$/i.test(value))path.setAttribute(key,value);
   }
  }
  // Some otherwise valid TeX attributes are dropped by HTML sanitisation.
  // Keep only their string value for the untrusted, non-HTML math renderer.
  const originals=new Map([...input.content.querySelectorAll('math[id][alttext]')].map(m=>[m.id,m.getAttribute('alttext')]));
  const safe=DOMPurify.sanitize(input.innerHTML,{
   ADD_URI_SAFE_ATTR:['alttext'],
   ADD_ATTR:['alttext'],RETURN_DOM_FRAGMENT:true,USE_PROFILES:{html:true,mathMl:true,svg:true},
   FORBID_TAGS:['style','form','button','input','textarea','select','audio','video','template'],
   FORBID_ATTR:['style','name','srcset'],ALLOW_DATA_ATTR:false
  });
  const article=safe.querySelector('article.ltx_document');
  if(!article||!article.querySelector('math'))throw Error('Missing article');
  for(const m of article.querySelectorAll('math[id]:not([alttext])')){
   if(originals.has(m.id))m.setAttribute('alttext',originals.get(m.id));
  }
  for(const marker of article.querySelectorAll('svg g[id^="diagram-label-"]')){
   const label=labels[Number(marker.id.slice(14))];
   if(!label)continue;
   const box=document.createElementNS(ns,'foreignObject');
   for(const [k,v] of label.attrs)if(v)box.setAttribute(k,v);
   for(const {tex,text} of label.parts){
    if(!tex){box.append(text);continue}
    const math=document.createElementNS('http://www.w3.org/1998/Math/MathML','math');
    math.setAttribute('alttext',tex);math.textContent=tex;box.append(math);
   }
   box.style.cssText='overflow:visible;font:12px/1 serif;text-align:center;white-space:nowrap';
   marker.replaceWith(box);
  }
  for(const el of article.querySelectorAll('[id]'))el.id='src-'+el.id;
  for(const el of article.querySelectorAll('svg *')){
   for(const attr of [...el.attributes]){
    if(attr.localName==='href'&&attr.value.startsWith('#'))attr.value='#src-'+attr.value.slice(1);
    else if(attr.value.includes('url(#'))attr.value=attr.value.replaceAll('url(#','url(#src-');
   }
  }
  for(const a of article.querySelectorAll('a[href]')){
   const href=a.getAttribute('href');
   if(href.startsWith('#'))a.href='#src-'+href.slice(1);
   else {const url=new URL(href,P.source); if(url.protocol==='https:'||url.protocol==='http:'){a.href=url;a.target='_blank';a.rel='noopener'}else a.removeAttribute('href')}
  }
  for(const img of article.querySelectorAll('img')){
   const url=new URL(img.getAttribute('src'),P.source);
   if(url.origin==='https://arxiv.org'){img.src=url;img.loading='lazy'}else img.removeAttribute('src');
  }
  body.replaceChildren(...article.childNodes);
 }
 titlePage(body);
 const notes=P.x, entries=Object.entries(notes), parts=entries.filter(([id])=>/^r\d+-/.test(id));
 const words=s=>new Set(s.toLowerCase().match(/[a-z]{4,}|\d{2,}/g)||[]);
 const overlap=(a,b)=>{let n=0;for(const w of a)if(b.has(w))n++;return n/Math.sqrt(Math.max(1,a.size*b.size))};
 const alias={};
 function mark(node,id){
  if(!node||node.dataset.r)return;
  node.classList.add('r');node.dataset.r=id;
 }
 if(edition){
  // The two chip-firing readers share a paper but have separate annotations.
  const mapped=new Set();
  function bind(node,key){
   if(!node||!notes[key]||node.dataset.r)return;
   const id=mapped.has(key)?'passage'+mapped.size:key;
   notes[id]=notes[key];mapped.add(id);mark(node,id);
  }
  bind(body,'front');bind(body.querySelector('h1'),'title');
  bind(body.querySelector('.ltx_authors'),'author');
  bind(body.querySelector('.ltx_abstract'),'abstract');
  const stanley={'S1.p1':'p-setup','S1.p2':'antichain','S1.p3':'p-hist','S1.p4':'p-unimodal',
   'S2.p1':'p-chains','S2.p2':'p-count','S2.p3':'proof','S2.p4':'proof','S2.p5':'p-examples',
   Thmexample1:'ex1',Thmconjecture1:'conj1',Thmtheorem1:'thm1',Thmremark1:'rem1'};
  let theorem='';
  for(const el of body.querySelectorAll('section,.ltx_theorem,.ltx_proof,figure,.ltx_para,.ltx_bibitem')){
   const id=el.id.slice(4), num=id.match(/^S(\d+)\.Thmtheorem(\d+)$/);
   if(num){
    const suffix=num[1]+num[2];
    theorem=['ex','thm','lem','rem','conj'].map(k=>k+suffix).find(k=>notes[k])||'';
    bind(el,theorem);
   }else if(id==='bib')bind(el,'refs');
   else if(el.matches('section'))bind(el,id.replace('.SS','').toLowerCase());
   else if(el.matches('figure'))bind(el,'fig'+id.split('.F').pop());
   else if(P.id==='stanley-20')bind(el,stanley[id]);
   else if(el.matches('.ltx_proof'))bind(el,notes['pf-'+theorem]?'pf-'+theorem:'pf'+theorem.replace(/^\D+/,''));
   else if(el.matches('.ltx_para'))bind(el,id.replace('.SS','').replace('.p','-p').toLowerCase());
   else if(el.matches('.ltx_bibitem'))bind(el,'ref'+id.replace(/^\D+/,''));
  }
  for(const el of body.querySelectorAll('p,figure,table.ltx_eqn_table,li')){
   if(!el.dataset.r)bind(el,el.closest('[data-r]').dataset.r);
  }
  for(const [id,x] of entries){
   const section=id.match(/^s\d+/)?.[0];
   if(!mapped.has(id))alias[id]=[id.split('.')[0],id.split('-')[0],section,'front'].find(k=>mapped.has(k));
   if(x.viz&&!P.figures[x.viz])P.figures[x.viz]=id;
  }
 }else if(P.companion||P.regions){
  // P.regions: the transcript already names the note for each passage.
  mark(body,'front');mark(body.querySelector('h1'),'title');
  if(P.regions)mark(body.querySelector('.author'),'authors');
 }else if(P.study){
  window.bindStudy(P,body,mark);
 }else{
 const heads=Array.from(body.querySelectorAll('h1:not(.title,.ltx_title_document),h2,h3,h4,h5,.ltx_title_abstract,.abstract-title,.ltx_title_bibliography'));
 const units=Array.from(body.querySelectorAll('p,li:not(:has(p)),table.ltx_eqn_table,figure,.csl-entry,pre,.ltx_bibitem:not(:has(p))'));
 const all=Array.from(body.querySelectorAll('*'));
 const pos=new Map(all.map((n,i)=>[n,i]));
 const sections=entries.filter(([id])=>/^r\d+$/.test(id));
 const anchors=[[0,0]];
 let previous=0;
 for(const h of heads){
  let best=.39,index=-1;
  const title=words(h.textContent);
  for(let j=previous;j<sections.length;j++){
   const score=overlap(title,words(sections[j][1].head));
   if(score>best){best=score;index=j}
  }
  if(index<0)continue;
  const id=sections[index][0], ix=parts.findIndex(([,x])=>x.parent===id);
  const unit=units.filter(u=>pos.get(u)<pos.get(h)).length;
  if(ix>=0 && unit<units.length){anchors.push([unit,ix]);previous=index+1;mark(h,id)}
 }
 anchors.push([units.length,parts.length]);
 const lex=parts.map(([,x])=>words(x.detail+' '+x.head+' '+x.say));
 mark(body,'front');body.classList.add('front');mark(body.querySelector('h1'),'title');mark(body.querySelector('.ltx_authors,.author,.date'),'authors');
 body.querySelector('h1')?.classList.add('ptitle');
 const used=new Set(), assigned=new Map();
 const numbers=parts.map(([,x])=>[x.kind,x.head].join(' '));
 function numbered(u){
  const tag=u.matches('table.ltx_eqn_table')?u.querySelector('.ltx_tag_equation')?.textContent.trim():'';
  const title=u.matches('p')?u.closest('.ltx_theorem')?.querySelector('.ltx_title_theorem')?.textContent.match(/(?:Theorem|Lemma|Proposition|Corollary) [\d.]*\d/)?.[0]:'';
  if(/^\(\d+\)$/.test(tag))return numbers.findIndex(k=>/^(?:Equation|Formula|Bound|Inequality|Definition)?s? ?\(/.test(k)&&k.split(' ').slice(0,2).join(' ').includes(tag));
  if(title)return numbers.findIndex(k=>k.startsWith(title+' '));
  return -1;
 }
 // Align in reading order between matched headings. Nearby distinctive terms
 // separate neighbouring proof steps when paragraphs wrap differently.
 for(let j=1;j<anchors.length;j++){
  const [a,b]=anchors[j-1], [z,y]=anchors[j];
  let last=b;
  for(let t=a;t<z;t++){
   const center=b+(y-b)*(t-a)/(z-a), terms=words(units[t].textContent);
   let best=-Infinity,idx=Math.min(parts.length-1,Math.max(last,Math.floor(center)));
   for(let k=Math.max(last,Math.floor(center)-3);k<Math.min(y,center+4);k++){
    let value=overlap(terms,lex[k])-.055*Math.abs(k-center);
    if(value>best){best=value;idx=k}
   }
   last=idx;
   // A printed number beats word overlap. This changes only the note shown.
   const exact=numbered(units[t]),[id,note]=parts[exact<0?idx:exact];
   const key=used.has(id)?'block'+t:id;used.add(id);notes[key]=note;assigned.set(units[t],key);
   mark(units[t],key);
  }
 }
 }
 const targets=new Map([...body.querySelectorAll('[data-r]')].map(n=>[n.dataset.r,n]));
 if(!edition&&!P.study&&!P.regions){
 const sections=entries.filter(([id])=>/^r\d+$/.test(id));
 for(const [i,[id,x]] of parts.entries()){
  if(targets.has(id))continue;
  const fallback=parts.slice(i+1).find(([k])=>targets.has(k))||parts.slice(0,i).reverse().find(([k])=>targets.has(k));
  if(fallback)alias[id]=fallback[0];
 }
 for(const [id] of sections){
  const first=parts.find(([,x])=>x.parent===id)?.[0];
  if(!targets.has(id))alias[id]=alias[first]||first;
 }
 for(const [id,x] of sections){
  const h=targets.get(id),s=h?.closest('section,.ltx_abstract,.abstract');
  if(s&&!s.dataset.r){h.removeAttribute('data-r');h.classList.remove('r');mark(s,id)}
 }
 }
 P.roadmap=P.roadmap.map(([id,...rest])=>[alias[id]||id,...rest]);
 P.glossary.forEach(g=>g[2]=alias[g[2]]||g[2]);
 const hash=location.hash.slice(1),dest=P.redirect[hash]||hash;
 if(alias[dest]||dest!==hash)history.replaceState(null,'','#'+(alias[dest]||dest));
 // Give every expression its own keyboard and pointer target. Keep upstream
 // MathML for constructs outside KaTeX's supported subset.
 const pending=new WeakMap();
 const mathObserver=window.IntersectionObserver?new IntersectionObserver(entries=>{
  for(const entry of entries)if(entry.isIntersecting){
   mathObserver.unobserve(entry.target);pending.get(entry.target)?.();pending.delete(entry.target);
  }
 },{rootMargin:'600px'}):null;
 let serial=0;
 for(const m of body.querySelectorAll('math,span.math')){
  const original=m.localName==='math',tex=original?m.getAttribute('alttext'):m.textContent.trim().slice(2,-2);
  const span=document.createElement('span'),id='formula'+(++serial);
  const block=m.closest('[data-r]'),context=notes[block?.dataset.r]||notes.front;
  const display=m.classList.contains('display')||m.getAttribute('display')==='block';
  const symbols=P.glossary.filter(([sym])=>sym===tex||sym.length>1&&tex?.includes(sym)&&(!P.study&&!P.written||!/[a-zA-Z]/.test(tex.charAt(tex.indexOf(sym)+sym.length)))).map(g=>g.slice(0,2)).slice(0,4);
  const rules=[
   [/\\(?:sum|prod)\b/,'The indices below and above the operator set the range. A sum adds the terms, while a product multiplies them.'],
   [/\\(?:binom|choose)\b/,'The binomial coefficient counts ways to choose the lower number of objects from the upper number, ignoring order.'],
   [/\\(?:forall|exists)\b/,'Read the quantifiers in order. A choice made after “for every” can depend on the object just introduced.'],
   [/\\(?:leq?|geq?)\b/,'Compare the expressions on either side. Equality is allowed at this bound.'],
   [/\\(?:iff|Leftrightarrow)\b/,'The implication goes both ways. Either condition can replace the other.'],
   [/\\(?:subseteq|supseteq)\b/,'The inclusion allows the two sets to coincide.'],
   [/\\(?:cap|cup)\b/,'An intersection keeps common elements. A union keeps elements from either set.']
  ];
  const hint=rules.find(([test])=>test.test(tex||''));
  notes[id]={...context,kind:'Formula',sym:symbols.length?symbols:context.sym,
   note:hint&&!P.written?hint[1]:context.note,...(P.study?window.studyMath(m,tex,context):{})};
  mark(span,id);span.classList.add(display?'display-math':'inline-math');
  m.replaceWith(span);
  if(tex)span.dataset.tex=tex;
  if(original){
   span.append(m);
   if(tex) {
    const render=()=>{
     try {
      const copy=document.createElement('span');
      katex.render(tex,copy,{displayMode:display,strict:'ignore',trust:false,throwOnError:true,maxExpand:1000,maxSize:30});
      span.replaceChildren(copy);
     } catch (_) { /* Keep the authoritative MathML. */ }
    };
    if(mathObserver&&!span.closest("table:not(.ltx_eqn_table),foreignObject")){pending.set(span,render);mathObserver.observe(span)}else render();
   }
   continue;
  }
  try{katex.render(tex.replace(/\\label\{[^}]*\}/g,'').replace(/\\(?:toprule|bottomrule|midrule)/g,'\\hline ').replace(/\\multicolumn\{1\}\{c\}/g,''),span,{displayMode:display,strict:'ignore',throwOnError:true,trust:false})}
  catch{span.textContent=tex;span.classList.add('tex-source')}
 }
 // Notes written for single sentences come first. They also cover the formulas inside each sentence.
 if(window.sentenceNotes)window.sentenceNotes.apply(P,body,mark);
 // Keep complete inline markup inside the sentence it belongs to.
 for(const p of P.written||window.sentenceNotes?.done?[]:body.querySelectorAll('p[data-r]')){
  if(p.querySelector((P.guide&&!P.source?'':'.display-math,')+'table,pre,[data-r]:not([data-tex])'))continue;
  const nodes=Array.from(p.childNodes);
  const groups=[[]];
  for(const n of nodes){
   if(n.nodeType!==3){groups.at(-1).push(n);continue}
   const segments=n.textContent.split(/(?<=[.!?])(?=\s+[A-Z])/);
   segments.forEach((text,i)=>{
    if(i)groups.push([]);
    groups.at(-1).push(document.createTextNode(text));
   });
  }
  if(groups.length<2)continue;
  const base=notes[p.dataset.r];
  const spans=groups.map(group=>{
   const el=document.createElement('span'),id='sentence'+(++serial);
   el.append(...group);
   const own=P.study?window.studySentence(el,base):{};
   notes[id]={...base,kind:'Sentence',...own};
   // A formula shares the explanation written for its own sentence.
   if(own.say)for(const f of el.querySelectorAll('[data-tex]')){const x=notes[f.dataset.r];if(x)notes[f.dataset.r]={...x,head:x.head.split(' · ')[0]+' · '+own.head,say:own.say,why:own.why,viz:own.viz}}
   if(own.viz)P.figures[own.viz]||=id;
   mark(el,id);return el;
  });
  p.replaceChildren(...spans);
 }
 // Section navigation and every original animation stay accessible even
 // where two editorial explanations share one source paragraph.
 P.visualAliases=alias;
 const choices=document.getElementById('figures');
 for(const [name,key] of Object.entries(P.figures)){
  const id=alias[key]||key;
  choices.add(new Option(window.plainMath(P.pics?.[name]?.head||notes[key].head),key));
  if(id!==key&&!notes[id].viz)notes[id]={...notes[id],viz:name};
 }
 choices.onchange=()=>{
   const key=choices.value;if(!key)return;
   const target=targets.get(alias[key]||key)||body.querySelector('[data-r="'+key+'"]');
   if(target){const saved=notes[target.dataset.r];notes[target.dataset.r]=notes[key];
    target.scrollIntoView({block:'start'});
    target.dispatchEvent(new CustomEvent('readerjump',{bubbles:true}));
    notes[target.dataset.r]=saved}
   choices.selectedIndex=0;
 };
 loading.remove();
 document.querySelectorAll('.tools button,.tools select').forEach(n=>n.disabled=false);
 startReader();
} catch(error){
 loading.textContent='The full text could not be loaded. Retry or use the original source above.';
 const b=document.createElement('button');b.className='btn';b.textContent='Retry';b.onclick=()=>location.reload();loading.append(' ',b);
 console.error(error);
}
})();
