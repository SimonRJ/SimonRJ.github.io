/* Source locations, figures and frame controls for the annotated reading copies.
   The original reader owns selection, keyboard navigation, the glossary and progress. */
'use strict';
window.PAPER = JSON.parse(document.getElementById('paper-data').textContent);
(() => {
  const P = window.PAPER, scenes = window.paperScenes;
  const $ = id => document.getElementById(id);
  const panel = $('panel'), inner = $('panelIn'), resume = $('resume');
  const old = location.hash.slice(1);
  if (Object.hasOwn(P.redirect,old)) history.replaceState(null,'','#'+P.redirect[old]);
  const storageKey = 'paper-position-' + P.id;
  function offerResume(id) {
    if (!id || !Object.hasOwn(P.x,id) || id==='front') return;
    resume.hidden=false;
    resume.dataset.go=id;
    resume.textContent='Resume · p. '+P.x[id].page;
  }
  try { offerResume(localStorage.getItem(storageKey)); } catch (_) { /* storage may be disabled */ }

  // Keep tap and keyboard controls on the same route as the other seven readers.
  const jump = document.createElement('button');
  jump.type='button';
  jump.hidden=true;
  document.body.append(jump);
  function menu(key, label, choices) {
    const s=$(key);
    s.add(new Option(label,''));
    for (const [id,name] of choices) s.add(new Option(name,id));
    s.onchange=()=>{
      if (!s.value) return;
      jump.dataset.go=s.value;
      jump.click();
      s.selectedIndex=0;
      s.blur();
      if(!original.hidden) original.scrollIntoView({block:'start'});
    };
  }
  menu('contents',P.roadmap.length+' sections',P.roadmap.map(([id,name,p])=>[id,name+' · '+p]));
  const pages=Object.entries(P.pages);
  menu('pages',pages.length+' pages',pages.map(([p,id])=>[id,'Page '+p]));
  menu('figures',Object.keys(P.figures).length+' visuals',Object.entries(P.figures).map(([v,id])=>
    [id,'p. '+P.x[id].page+' · '+(v==='example'?'Interactive example':scenes[v].title)]));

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
  // Each mathematical picture has a static figure in the paper and a working model in the panel.
  document.querySelectorAll('[data-plate]').forEach(plate=>{
    const scene=scenes[plate.dataset.plate],svg=canvas(scene);
    const caption=scene.draw(scene.poster??Math.ceil(scene.last*.6),painter(svg));
    svg.setAttribute('aria-label',scene.title+'. '+caption);
    plate.prepend(svg);
    plate.querySelector('figcaption').lastChild.textContent=' '+scene.title;
  });
  if (document.fonts) document.fonts.ready.then(()=>document.querySelectorAll('.plate svg').forEach(fit));

  function mount(box,scene) {
    box.classList.add('demo','motion');
    box.innerHTML='<h3></h3><div class="frames"><button type="button" class="run">Play</button>'+
      '<button type="button" aria-label="Previous frame">‹</button><input type="range" min="0" step="1" aria-label="Animation frame">'+
      '<button type="button" aria-label="Next frame">›</button><span></span></div><output aria-live="off"></output>';
    box.firstChild.textContent=scene.title;
    const svg=canvas(scene),g=painter(svg),bar=box.querySelector('.frames');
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
      svg.replaceChildren();
      out.textContent=scene.draw(at,g);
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
        if (!box.isConnected||document.hidden||document.body.classList.contains('sheet-min')) return stop();
        draw(at+1);
      },delay);
    };
    box.addEventListener('keydown',e=>{
      if(e.target===slider) return;
      if(e.key==='ArrowLeft'||e.key==='ArrowRight'){
        e.preventDefault();e.stopPropagation();move(at+(e.key==='ArrowRight'?1:-1));
      }
    });
    draw(0);
  }

  window.READER_VIZ=[(viz,H)=>{
    viz.example=box=>{box.classList.add('demo');window.paperExample(box)};
    Object.entries(scenes).forEach(([name,scene])=>{viz[name]=box=>mount(box,scene)});
  }];

  // The desktop comparison opens the unmodified PDF at its source on request.
  // Page links are always available, including on phones and in browsers without an inline PDF renderer.
  const compare=$('compare'), original=$('original'), sheet=$('paper');
  const desktop=matchMedia('(min-width:960px)');
  const nativePDF=navigator.pdfViewerEnabled && !(navigator.maxTouchPoints>1 && /Macintosh|iPad|iPhone/.test(navigator.userAgent));
  let currentPage=1, shownPage=0, pdf=P.pdf;
  function showPage() {
    if(original.hidden || shownPage===currentPage) return;
    shownPage=currentPage;
    $('source-page').textContent='Page '+currentPage+' of '+pages.length;
    $('direct').href=P.pdf+'#page='+currentPage;
    // A new element applies the PDF page fragment even in viewers which ignore hash changes.
    const frame=document.createElement('iframe');
    frame.title='Original paper, page '+currentPage;
    frame.referrerPolicy='no-referrer';
    frame.src=pdf+'#page='+currentPage+'&view=FitH';
    $('source-frame').replaceChildren(frame);
  }
  function setOriginal(on){
    original.hidden=!on;
    sheet.hidden=on;
    compare.setAttribute('aria-pressed',String(on));
    compare.textContent=on?'Reading copy':'Read with PDF';
    const toggle=inner.querySelector('.source-switch');
    if(toggle) toggle.textContent=compare.textContent;
    if(on) {
      if(!sheet.querySelector('.sel')) $('start').click();
      showPage();
      original.scrollIntoView({block:'start'});
    } else {
      shownPage=0;
      $('source-frame').replaceChildren();
      (sheet.querySelector('.sel')||sheet).scrollIntoView({block:'start'});
    }
  }
  function useViewer() {
    compare.hidden=!nativePDF||!desktop.matches;
    if (compare.hidden&&!original.hidden) setOriginal(false);
  }
  useViewer();
  desktop.addEventListener('change',useViewer);
  compare.onclick=async()=>{
    // GitHub serves raw files as downloads. Give the browser the PDF MIME type.
    if(original.hidden && pdf.startsWith('https://raw.githubusercontent.com/')){
      compare.disabled=true;compare.textContent='Opening PDF…';
      try {
        const res=await fetch(pdf,{credentials:'omit',referrerPolicy:'no-referrer'});
        if(!res.ok) throw new Error('PDF unavailable');
        const file=await res.blob();
        if(await file.slice(0,5).text()!=='%PDF-') throw new Error('Unexpected format');
        pdf=URL.createObjectURL(new Blob([file],{type:'application/pdf'}));
      } catch(_) {
        compare.textContent='Use Original PDF ↗';
        return;
      } finally { compare.disabled=false; }
    }
    setOriginal(original.hidden);
  };
  $('close-pdf').onclick=()=>setOriginal(false);

  // Keep each step paired to its PDF page, even on a phone with the sheet collapsed.
  P.selected=(id,index,total)=>{
    const pg=P.x[id].page;
    currentPage=pg;
    showPage();
    const line=document.createElement('div');
    line.className='part-line';
    const pos=document.createElement('span');
    pos.textContent='Part '+(index+1)+' of '+total;
    const page=document.createElement('a');
    page.href=P.pdf+'#page='+pg;
    page.target='_blank';page.rel='noopener';page.textContent='PDF page '+pg+' ↗';
    const top=document.createElement('button');
    top.type='button';top.textContent='Contents';
    top.onclick=()=>{
      if (innerWidth<960) {
        panel.classList.remove('expanded');
        document.body.classList.add('sheet-min');
        panel.scrollTop=0;
      }
      $('contents').focus({preventScroll:true});
      $('contents').scrollIntoView({block:'center'});
    };
    line.append(pos,top,page);
    if (!compare.hidden) {
      const toggle=document.createElement('button');
      toggle.type='button';toggle.className='source-switch';
      toggle.textContent=original.hidden?'Read with PDF':'Reading copy';
      toggle.onclick=()=>compare.click();
      line.insertBefore(toggle,page);
    }
    inner.querySelector('.p-top').after(line);
    const hide=$('pmin'), expand=document.createElement('button');
    expand.type='button';expand.className='p-expand';
    function label(){
      const full=panel.classList.contains('expanded');
      expand.textContent=full?'Reduce':'Expand';
      expand.setAttribute('aria-pressed',String(full));
      hide.setAttribute('aria-label',document.body.classList.contains('sheet-min')?'Show explanation':'Hide explanation');
    }
    label();
    expand.onclick=()=>{panel.classList.toggle('expanded');label()};
    hide.addEventListener('click',()=>{
      panel.scrollTop=0;panel.classList.remove('expanded');queueMicrotask(label);
    });
    hide.before(expand);
    offerResume(id);
    try{localStorage.setItem(storageKey,id)}catch(_){}
  };
})();
