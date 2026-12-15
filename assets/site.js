(() => {
  'use strict';
  const $ = s => document.querySelector(s);
  const $$ = s => Array.from(document.querySelectorAll(s));
  const paths = {
    paper:'<path d="M14 2H5v20h14V7z M14 2v6h5 M9 12h6M9 16h5"/>',
    video:'<rect x="2" y="4" width="20" height="16" rx="3"/><path d="m10 9 5 3-5 3z" fill="currentColor"/>',
    play:'<path d="M5 3.8v16.4q0 1 1 .45l14-8q1-.65 0-1.3L6 3.35q-1-.55-1 .45" stroke="none" fill="currentColor"/>',
    slides:'<path d="M2 4h20M4 4v13h16V4M12 17v5m-4 0 4-5 4 5M8 9h8m-8 4h5"/>',
    lean:'<path d="m7 6-5 6 5 6m10-12 5 6-5 6M14 3l-4 18"/>',
    quote:'<path d="M9 5C4 6 2 10 2 15v4h8v-8H6Q6 9 9 8zM21 5c-5 1-7 5-7 10v4h8v-8h-4q0-2 3-3z" fill="currentColor" stroke="none"/>',
    search:'<circle cx="10.5" cy="10.5" r="7.25"/><path d="m16 16 5 5"/>',
    arrow:'<path d="M5 19 19 5M6 5h13v13"/>', right:'<path d="M3 12h18m-7-7 7 7-7 7"/>', up:'<path d="M12 21V3m-7 7 7-7 7 7"/>',
    close:'<path d="m6 6 12 12M6 18 18 6"/>', plus:'<path d="M4 12h16M12 4v16"/>',
    menu:'<path d="M2 5h20M2 12h20M2 19h20"/>',
    copy:'<rect x="8" y="8" width="13" height="13" rx="2"/><path d="M15 5V3H3v12h2"/>',
    down:'<path d="M12 2v13M6 9l6 6 6-6M3 16v5h18v-5"/>',
    github:'<path stroke="none" fill="currentColor" d="M12 .7a11.6 11.6 0 0 0-3.67 22.6c.58.1.8-.25.8-.56v-2.18c-3.27.72-3.96-1.37-3.96-1.37-.53-1.35-1.3-1.71-1.3-1.71-1.07-.73.08-.72.08-.72 1.17.08 1.79 1.2 1.79 1.2 1.05 1.8 2.75 1.28 3.42.98.1-.76.4-1.27.74-1.56-2.6-.3-5.34-1.3-5.34-5.8 0-1.28.46-2.33 1.2-3.16-.12-.3-.52-1.5.12-3.12 0 0 .99-.32 3.22 1.2a11.2 11.2 0 0 1 5.86 0c2.24-1.52 3.22-1.2 3.22-1.2.64 1.62.24 2.82.12 3.12a4.55 4.55 0 0 1 1.2 3.16c0 4.51-2.75 5.5-5.36 5.79.42.37.8 1.08.8 2.18v3.2c0 .31.22.67.81.56A11.6 11.6 0 0 0 12 .7Z"/>'
  };
  const icon = id => '<svg class="icon" aria-hidden="true" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="1.75" stroke-linecap="round" stroke-linejoin="round">'+paths[id]+'</svg>';

  const esc = t => String(t).replace(/[&<>"']/g,c=>({'&':'&amp;','<':'&lt;','>':'&gt;','"':'&quot;',"'":'&#39;'}[c]));
  const asset = p => window.localResource ? window.localResource(p) : p;
  const canDialog = typeof document.getElementById('dialog').showModal === 'function';
  const destination = work => work.reader || work.file;
  const date = day => new Date(day+'T00:00:00Z').toLocaleDateString('en-AU',{timeZone:'UTC',day:'numeric',month:'long',year:'numeric'});
  const catalogue = window.OPAC;
  const featured = catalogue[0];
  const first = kind => featured.works.find(w=>w.kind === kind);
  $('#hero-id').textContent = featured.id.toUpperCase();
  $('#date').dateTime = featured.date;
  $('#date').textContent = date(featured.date);
  $('#hero-title').textContent = featured.title;
  $('#summary').textContent = featured.summary;
  $('#art').src = asset(featured.art);
  $('#art').alt = featured.alt;
  $('#read').href = asset(destination(first('paper')));
  if(first('video')) {
    $('#watch').href = asset(destination(first('video')));
    if (canDialog && first('video').youtube) $('#watch').onclick = e => {e.preventDefault(); showFilm(featured, first('video'));};
  } else $('#watch').hidden=true;
  const modal=$('#dialog'), body=$('#body');
  const show = (title, content, movie=false) => {
    modal.classList.toggle('movie',movie);
    $('#dialog-title').textContent = title;
    body.innerHTML = content;
    if(!modal.open) modal.showModal();
    modal.scrollTop=0;
  };
  $('#close').onclick=()=>modal.close();
  modal.onclose=()=>{body.textContent='';};
  modal.onclick=e=>{
    if(e.target!==modal) return;
    const r=modal.getBoundingClientRect();
    if(e.clientX<r.left||e.clientX>r.right||e.clientY<r.top||e.clientY>r.bottom) modal.close();
  };
  const ext='';
  const link = (file,label,attrs=ext) => '<a href="'+esc(asset(file))+'"'+attrs+'>'+label+'</a>';
  const download = file => ' download="'+esc(file.split('/').pop())+'"';
  function showFilm(project,work) {
    const youtube = /^[A-Za-z0-9_-]{11}$/.test(work.youtube||'');
    const player = youtube ?
      '<iframe src="https://www.youtube-nocookie.com/embed/'+work.youtube+'?autoplay=1" title="'+esc(work.title)+'" allow="autoplay; encrypted-media; picture-in-picture" allowfullscreen></iframe>' :
      '<video playsinline controls autoplay muted aria-label="'+esc(work.title)+'" poster="'+esc(asset(work.poster))+'" src="'+esc(asset(work.file))+'"></video>';
    let links = work.transcript ? link(work.transcript,'Read transcript') : '';
    const slides = project.works.find(w=>w.kind==='slides');
    if(slides) links+=link(slides.file,'Open slides');
    if(work.file) links+=link(work.file,'Download MP4',download(work.file));
    show(project.id.toUpperCase()+' · '+work.label,player+'<div class="video-links">'+links+'<button class="cite">'+icon('quote')+' Cite video</button></div>',true);
    $('#body .cite').onclick=()=>cite(project,work);
  }
  const doi = w => /^10\.\d{4,9}\/[-._;()/:A-Z0-9]+$/i.test(w.doi||'') ? w.doi : '';
  const titles = {video:'Silent video',paper:'Preprint',lean:'Formal proof, Lean 4',slides:'Presentation slides'};
  const citeType = {video:'VIDEO',paper:'UNPB',lean:'COMP',slides:'SLIDE'};
  function cite(p,w) {
    const title=w.title||p.title, year=p.date.slice(0,4), d=doi(w);
    const url=d?'https://doi.org/'+d:'https://simonrj.github.io/'+w.file;
    const citeURL=d||(!window.localResource && location.hostname==='simonrj.github.io') ? url : '';
    const typeName = w.kind==='paper' && w.label==='Illustrated note' ? w.label : titles[w.kind];
    const citation='Watts, Simon ('+year+'). '+title+'. '+typeName+'.'+(d?' Zenodo.':'')+(citeURL?' '+citeURL:'');
    const fields = {author:'Watts, Simon',title:'{'+title+'}',year,howpublished:typeName};
    if(d) Object.assign(fields,{publisher:'Zenodo',doi:d});
    if(citeURL) fields.url=citeURL;
    const bibtex='@misc{Watts'+year+p.id.replace('-','').toUpperCase()+w.kind+',\n'+Object.entries(fields).map(([k,v])=>'  '+k+' = {'+v+'}').join(',\n')+'\n}';
    const ris=['TY  - '+citeType[w.kind],'AU  - Watts, Simon','TI  - '+title,'PY  - '+year,d?'DO  - '+d:'',citeURL?'UR  - '+citeURL:'','ER  - '].filter(Boolean).join('\n');
    const values=[citation,bibtex,ris];
    const status=d?link(url,'DOI '+esc(d)):(p.id==='opac-038' ? link('https://doi.org/10.5281/zenodo.25224583','Archived with the preprint · DOI 10.5281/zenodo.25224583') : (p.id==='stanley-22'?'For the original counterexamples, cite '+link('https://arxiv.org/abs/2607.26364','Prajapati')+' and '+link('https://arxiv.org/abs/2607.21508','Matherne and Morales')+'.':'No DOI is listed for this version.'));
    show('Cite this '+({paper:'paper',lean:'proof',video:'video',slides:'slide deck'}[w.kind]),
      '<p>'+esc(p.id.toUpperCase())+' · '+esc(date(p.date))+'<br>'+status+'</p><div class="tabs" role="group" aria-label="Citation format">'+
      ['Text','BibTeX','RIS'].map((t,i)=>'<button aria-pressed="'+(i===0)+'">'+t+'</button>').join('')+
      '</div><pre id="citation" tabindex="0"></pre><div class="video-links"><button data-copy="citation">'+icon('copy')+'Copy citation</button><a id="save-cite">Download</a></div>');
    const tabs=$$('.tabs button');
    const change=i=>{
      tabs.forEach((b,n)=>b.setAttribute('aria-pressed',n===i));
      $('#citation').textContent=values[i];
      $('#save-cite').href='data:text/plain;charset=utf-8,'+encodeURIComponent(values[i]+'\n');
      $('#save-cite').download=p.id+'-'+w.kind+'.'+['txt','bib','ris'][i];
    };
    tabs.forEach((b,i)=>b.onclick=()=>change(i));change(0);
  }
  document.addEventListener('click',async e=>{
    const b=e.target.closest('[data-copy]');if(!b||b.disabled)return;
    const src=document.getElementById(b.dataset.copy),original=b.innerHTML;b.disabled=true;
    let ok=false;
    try {await navigator.clipboard.writeText(src.textContent);ok=true;} catch {
      const r=document.createRange();r.selectNodeContents(src);
      const s=window.getSelection();s.removeAllRanges();s.addRange(r);
      try {ok=document.execCommand('copy');}catch{}
      if(ok)s.removeAllRanges();
    }
    b.textContent=ok?'Copied':'Select and copy the text above';
    setTimeout(()=>{b.innerHTML=original;b.disabled=false;},2000);
  });
  const filters={all:['paper','video','slides','lean'],papers:['paper'],explainers:['video','slides'],proofs:['lean']};
  let filter='all';
  function render() {
    const results=$('#results'), q=$('#query').value.trim().toLowerCase().replace(/[- ]/g,'');
    const list=document.createDocumentFragment();
    $$('#filters button').forEach(b=>b.setAttribute('aria-pressed',b.dataset.key===filter));
    for(const p of catalogue) for(const w of p.works) {
      if(!filters[filter].includes(w.kind))continue;
      const hay=[p.id,p.title,w.title,w.label,w.info,w.kind,w.file,w.source,w.doi].join(' ').toLowerCase().replace(/[- ]/g,'');
      if(q&&!hay.includes(q))continue;
      const row=document.createElement('article'), title=w.title||p.title;
      row.id=p.id+'-'+w.kind;row.className='resource';
      const meta=[];
      if(p.guide)meta.push(link(p.guide.includes('/')?p.guide:'#'+p.guide,esc(p.id.toUpperCase()),' class="chip"'));
      else meta.push('<span class="chip">'+esc(p.id.toUpperCase())+'</span>');
      meta.push('<span>'+esc(w.info)+'</span>');
      if(w.reader)meta.push(link(w.file,w.kind==='video'?'MP4':'PDF',' class="extra"'));
      if(w.source)meta.push(link(w.source,'LaTeX',' class="extra"'+download(w.source)));
      if(w.transcript)meta.push(link(w.transcript,'Transcript',' class="extra"'+ext));
      if(w.repo&&!window.localResource&&location.hostname==='simonrj.github.io')meta.push(link(w.repo,'GitHub',' class="extra"'+ext));
      if(w.report)meta.push(link(p.id==='opac-038'?'#verification':w.report,'Verification',' class="extra"'));
      if(doi(w))meta.push(link('https://doi.org/'+doi(w),'DOI '+esc(doi(w)),' class="extra"'+ext));
      const attrs=w.kind==='lean'?download(w.file):ext;
      const label=w.reader?({paper:'Read',video:'Watch',slides:'View'})[w.kind]:({paper:'PDF',video:'Watch',slides:'PDF',lean:'Get ZIP'})[w.kind];
      
      row.innerHTML='<span class="format '+w.kind+'">'+icon(w.kind)+'</span><div class="work">'+
        link(destination(w),esc(title),' class="item-title"'+attrs)+'<div class="chapter">'+meta.join('')+'</div></div>'+
        '<div class="actions"><button class="cite" aria-label="Cite '+esc(w.label)+' for '+esc(p.id)+'">'+icon('quote')+' Cite</button>'+
        link(destination(w),label,' class="open" aria-label="'+label+' · '+esc(w.label)+'"'+attrs)+'</div>';
      if(canDialog) row.querySelector('.cite').onclick=()=>cite(p,w); else row.querySelector('.cite').remove();
      if(w.kind==='video' && canDialog && w.youtube)row.querySelectorAll('.open,.item-title').forEach(a=>a.onclick=e=>{e.preventDefault();showFilm(p,w);});
      list.appendChild(row);
    }
    results.textContent='';
    results.appendChild(list);
    const n=results.children.length;
    $('#found').textContent=n+' result'+(n===1?'':'s');
    if(!n) {
      results.innerHTML='<div class="empty">No matching resources. <button class="text-link">Show all</button></div>';
      results.querySelector('button').onclick=()=>{filter='all';$('#query').value='';render();};
    }
  }
  $$('#filters button').forEach(b=>b.onclick=()=>{filter=b.dataset.key;render();});
  function search(open){
    $('#seek').hidden=!open;$('#search').setAttribute('aria-expanded',open);
    if(open)$('#query').focus();
    else {$('#query').value='';render();$('#search').focus();}
  }
  $('#search').onclick=()=>search($('#seek').hidden);
  $('#clear').onclick=()=>search(false);$('#query').oninput=render;
  document.addEventListener('keydown',e=>{
    if(e.key==='Escape'&&!modal.open&&!$('#seek').hidden)search(false);
  });
  function go(hash){
    if(hash==='home'||hash===''){filter='all';$('#query').value='';render();window.scrollTo(0,0);return;}
    if(Object.prototype.hasOwnProperty.call(filters,hash)) {
      filter=hash;$('#query').value='';render();$('#library').scrollIntoView();return;
    }
    const section=document.getElementById(hash);
    if(!section)return;
    if(section.tagName==='DETAILS')section.open=true;
    section.scrollIntoView();
  }
  document.addEventListener('click',e=>{
    const a=e.target.closest('a[href^="#"]');
    if(!a||e.ctrlKey||e.metaKey||e.shiftKey||e.altKey)return;
    const hash=a.getAttribute('href');
    if(hash!==location.hash) {
      try {history.pushState(null,'',hash);}
      catch(_) {go(hash.slice(1));return;}
    }
    e.preventDefault();
    go(hash.slice(1));
  });
  window.addEventListener('popstate',()=>go(location.hash.slice(1)));
  $$('tbody tr').forEach(row=>{
    row.addEventListener('click', e=>{
      if(!e.target.closest('label')) row.querySelector('label').click();
    });
  });
  render();
  $('.tools').hidden=false;
  $('[data-copy="commands"]').hidden=false;
  if(canDialog) $('.plain-cite').hidden=true;
  if(location.hash)go(location.hash.slice(1));
})();
