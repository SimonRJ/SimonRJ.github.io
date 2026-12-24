/* Original paper surface. The source PDF supplies every glyph and illustration.
   Coordinates are measured in PDF points from the upper left of the source page.
   Notes live in the shared reader panel. The two layers never replace each other. */
'use strict';
(() => {
  const P=window.PAPER;
  const $=id=>document.getElementById(id);
  const sheet=$('paper'), tools=document.querySelector('.paper-tools');
  const pageNumber=$('pageNumber'), leaves=[...sheet.querySelectorAll('.leaf')];
  const pages=P.original.pages.map((geometry,i)=>{
    const leaf=leaves[i], el=leaf.querySelector('.paper-page');
    const lookup=new Map();
    const boxes=[];
    function add(key,bounds,figure=false){
      if(!lookup.has(key)) lookup.set(key,[]);
      for(const [x,y,r,b] of bounds){
        const prior=lookup.get(key).find(z=>z.x===x&&z.y===y&&z.r===r&&z.b===b);
        if(prior){prior.figure ||= figure;continue}
        const box={x,y,r,b,key,figure};
        boxes.push(box);
        lookup.get(key).push(box);
      }
    }
    geometry.regions.forEach(([key,rects])=>add(key,rects));
    for(const [key,rects] of Object.entries(geometry.figures||{})) add(key,rects,true);
    return {geometry,leaf,el,boxes,lookup,num:i+1,media:el.querySelector('.source-media'),
      wait:el.querySelector('.page-wait'),scroll:el.parentElement,wanted:false,serial:0};
  });
  const regionEls=new Map([...sheet.querySelectorAll('[data-r]')].map(el=>[el.dataset.r,el]));
  const active=new Set();
  const zooms=[1,1.25,1.5,1.85,2.3,2.9,3.5];
  const reduced=window.matchMedia&&matchMedia('(prefers-reduced-motion: reduce)').matches;
  let zoom=0,fitText=true,source,api,hand,chosen,hovered,hoverTimer,lastPage=1;
  let useNative=P.native,pausedUntil=0;
  const nativeOK=navigator.pdfViewerEnabled;
  const status=$('pdf-error');
  function report(msg) {
    status.hidden=false;status.textContent=msg+' ';
    const file=document.createElement('button');
    file.type='button';file.textContent='Open local PDF';
    file.onclick=()=>$('local-pdf').click();
    status.append(file);
  }
  const pageFor=id=>pages[P.x[id].page-1];
  function marker(box, pg, cls){
    const {w,h}=pg.geometry,m=document.createElement('i');
    m.className='ink-mark '+cls;
    const pad=box.figure ? 0 : .75;
    m.style.cssText='left:'+100*(box.x-pad)/w+'%;top:'+100*(box.y-pad)/h+'%;width:'+100*(box.r-box.x+2*pad)/w+'%;height:'+100*(box.b-box.y+2*pad)/h+'%';
    m.setAttribute('aria-hidden','true');
    return m;
  }
  let paintLayer=[];
  P.paint=(id,preview)=>{
    paintLayer.forEach(el=>el.remove());paintLayer=[];
    if(!preview)chosen=id;
    const pg=pageFor(id);
    const add=(p,b)=>{
      const el=marker(b,p,preview?'probe':'selected');
      p.el.append(el);paintLayer.push(el);
    };
    for (const b of pg.lookup.get(id)||[])add(pg,b);
    if(id==='front')for(const b of pg.lookup.get('title')||[])add(pg,b);
    for(const p of pages)if(p!==pg&&p.geometry.figures?.[id]){
      for(const b of p.lookup.get(id))add(p,b);
    }
    if(!preview){
      hovered=null;
      if(!pg.wanted&&window.IntersectionObserver&&window.fetch)want(pg);
    }
  };
  function nearest(e){
    const direct=e.target.closest('[data-r]');
    if(direct)return direct.dataset.r;
    const node=e.target.closest('.paper-page');
    if(!node)return;
    const p=pages[+node.parentElement.parentElement.dataset.page-1],r=node.getBoundingClientRect();
    const x=(e.clientX-r.left)*p.geometry.w/r.width,y=(e.clientY-r.top)*p.geometry.h/r.height;
    let best,dist=Infinity;
    for(const z of p.boxes){
      const dx=Math.max(z.x-x,0,x-z.r),dy=Math.max(z.y-y,0,y-z.b);
      if(z.figure&&!dx&&!dy)return z.key;
      const d=dx*dx+dy*dy*5;
      if(d<dist) {dist=d;best=z.key}
    }
    if(dist<1100)return best;
  }
  function cancelPreview(){clearTimeout(hoverTimer);hovered=null}
  let down,hoverY;
  P.attach=controller=>{
    hand=controller;
    sheet.addEventListener('pointerdown',e=>{cancelPreview();down=[e.clientX,e.clientY]});
    sheet.addEventListener('pointermove',e=>{
      if(e.pointerType!=='mouse'||e.buttons||innerWidth<960||performance.now()<pausedUntil)return;
      const id=nearest(e);
      if(hovered===id)return;
      hoverY=window.scrollY;
      cancelPreview();hovered=id;
      if(id)hoverTimer=setTimeout(()=>hand.preview(id),115);
    });
    sheet.addEventListener('pointerleave',()=>{cancelPreview();hovered=null});
    sheet.addEventListener('click',e=>{
      if(e.target.closest('a,button,input,select'))return;
      if(e.detail&&down&&Math.hypot(e.clientX-down[0],e.clientY-down[1])>7)return;
      if(e.detail&&window.getSelection()?.toString())return;
      const id=nearest(e);
      if(id){
        cancelPreview();hand.activate(id);pausedUntil=performance.now()+310;
        // A phone's explanation drawer should never cover the tapped line.
        if(innerWidth<960&&e.detail){
          const edge=innerHeight-$('panel').offsetHeight;
          if(e.clientY>edge-25)window.scrollBy(0,e.clientY-Math.max(95,edge*.48));
        }
      }
    });
    sheet.addEventListener('focusin',e=>{
      if(e.target.dataset.r&&e.target.matches(':focus-visible'))hand.preview(e.target.dataset.r);
    });
    $('labels').addEventListener('click',()=>requestAnimationFrame(()=>{
      for(const p of active)labels(p);
    }));
  };
  function labels(p){
    p.el.querySelectorAll('.hint').forEach(h=>h.remove());
    if(!document.body.classList.contains('labels'))return;
    const f=document.createDocumentFragment();
    for(const b of p.boxes)f.append(marker(b,p,'hint'+(P.x[b.key].viz?' illustrated':'')));
    p.el.append(f);
  }
  function measure(p) {
    const cut=fitText?p.geometry.pad:0;
    const scale=zooms[zoom]/(1-2*cut);
    p.el.style.width=(100*scale)+'%';
    p.scroll.scrollLeft=Math.max(0,(p.el.clientWidth-p.scroll.clientWidth)/2);
    p.el.style.setProperty('--total-scale-factor',p.el.getBoundingClientRect().width/p.geometry.w);
  }
  function setPage(n){
    lastPage=n;
    if(document.activeElement!==pageNumber)pageNumber.value=n;
    $('pageBack').disabled=n===1;$('pageNext').disabled=n===pages.length;
  }
  function position(){
    const cutoff=tools.getBoundingClientRect().bottom+Math.min(182,innerHeight*.22);
    let n=1;
    for(const p of pages){if(p.leaf.getBoundingClientRect().top>cutoff)break;n=p.num}
    setPage(n);
  }
  let requested=false;
  window.addEventListener('scroll',()=>{
    // The scroll event may arrive *after* the pointer has already reached
    // the new position. Only invalidate a hit when the paper has moved.
    if(hovered && Math.abs(window.scrollY-hoverY)>1)cancelPreview();
    if(!requested){requested=true;requestAnimationFrame(()=>{position();requested=false})}
  },{passive:true});
  function pan(p,b){
    if(!b)return;
    const left=b.x*p.el.clientWidth/p.geometry.w,right=b.r*p.el.clientWidth/p.geometry.w;
    if(left<p.scroll.scrollLeft-1||right>p.scroll.scrollLeft+p.scroll.clientWidth+1)
      p.scroll.scrollLeft=Math.max(0,left-Math.max(15,(p.scroll.clientWidth-(right-left))*.5));
  }
  P.focusRegion=id=>{
    const p=pageFor(id),target=regionEls.get(id);
    cancelPreview(); pausedUntil=performance.now()+550;
    want(p);setPage(p.num);pan(p,p.lookup.get(id)?.[0]);
    const y=target.getBoundingClientRect().top,top=tools.offsetHeight+20;
    const bottom=innerHeight*(innerWidth<960?.37:.78);
    if(y<top||y>bottom||id==='front'){
      window.scrollBy({top:y-top-(innerWidth<960?2:58),behavior:reduced?'auto':'smooth'});
    }
  };
  function navigate(n){
    const p=pages[Math.max(1,Math.min(pages.length,Math.trunc(n)||1))-1];
    hand.select(P.pages[p.num],false);
    pausedUntil=performance.now()+600;
    p.leaf.scrollIntoView({block:'start',behavior:reduced?'auto':'instant'});
    setPage(p.num);
  }
  $('pageBack').onclick=()=>navigate(lastPage-1);
  $('pageNext').onclick=()=>navigate(lastPage+1);
  pageNumber.onchange=()=>{const i=+pageNumber.value;pageNumber.blur();navigate(i)};
  pageNumber.onkeydown=e=>{if(e.key==='Enter')pageNumber.blur()};
  function resize(keep=true){
    const here=pages[lastPage-1],r=here.el.getBoundingClientRect();
    const dy=(tools.getBoundingClientRect().bottom-r.top)/r.height;
    for(const p of pages)measure(p);
    if(keep&&dy>0&&dy<1){
      const next=here.el.getBoundingClientRect();
      window.scrollBy(0,next.top+dy*next.height-tools.getBoundingClientRect().bottom);
    }
    if(chosen&&pageFor(chosen)===here)pan(here,here.lookup.get(chosen)?.[0]);
    for(const p of active)paintPage(p);
    $('fit').textContent=fitText||zoom?'Fit page':'Fit text';
    $('minus').disabled=!zoom&&!fitText;
    $('plus').disabled=zoom===zooms.length-1;
  }
  $('fit').onclick=()=>{fitText=zoom?false:!fitText;zoom=0;resize()};
  $('minus').onclick=()=>{if(zoom)zoom--;else fitText=false;resize()};
  $('plus').onclick=()=>{zoom=Math.min(zooms.length-1,zoom+1);resize()};
  let adjust,lastWidth=innerWidth;
  window.addEventListener('resize',()=>{
    // iOS also emits a resize while hiding its address bar.
    if(lastWidth===innerWidth)return;
    lastWidth=innerWidth;
    clearTimeout(adjust);adjust=setTimeout(()=>resize(false),175);
  });

  function want(p) {
    if(p.wanted)return;
    p.wanted=true;active.add(p);
    labels(p);paintPage(p);
  }
  function release(p){
    if(!p.wanted)return;
    p.el.querySelectorAll('.hint').forEach(h=>h.remove());
    p.wanted=false;p.serial++;active.delete(p);
    p.task?.cancel();p.layer?.cancel();p.task=p.layer=null;
    p.media.replaceChildren();p.wait.hidden=false;
  }
  function nativePage(p){
    if(p.media.querySelector('iframe'))return;
    const frame=document.createElement('iframe');
    // In Chromium, fitting a PDF to an iframe can round the two zoom
    // factors differently after a jump. A fixed 96 dpi viewport takes
    // exactly 4/3 CSS pixels per PDF point. Scale that viewport with
    // the paper and clip only the viewer shadow and scrollbar.
    const fixed=navigator.vendor==='Google Inc.'&&P.native;
    if(fixed){
      const gutter=Math.max(0,innerWidth-document.documentElement.clientWidth);
      const {w,h}=p.geometry;
      frame.style.setProperty('width',(w*4/3+gutter+10)+'px','important');
      frame.style.setProperty('height',(h*4/3+10)+'px','important');
      frame.style.transformOrigin='top left';
      frame.style.transform='scale(calc(var(--total-scale-factor) * .75)) translate(-5px,-3px)';
    }
    frame.title='Original page '+p.num;
    frame.referrerPolicy='no-referrer';
    frame.tabIndex=-1;
    frame.setAttribute('aria-hidden','true');
    frame.onload=()=>{p.wait.hidden=true};
    frame.src=(P.editionURL||P.pdf)+'#page='+p.num+'&toolbar=0&navpanes=0&scrollbar=0&'+(fixed?'zoom=100':'view=Fit');
    p.media.replaceChildren(frame);
  }
  async function paintPage(p) {
    if(!p.wanted)return;
    if(useNative){nativePage(p);return}
    if(!source)return;
    const serial=++p.serial;
    p.task?.cancel();p.layer?.cancel();
    try{
      const page=await source.getPage(p.num);
      if(p.serial!==serial)return;
      const {w,h}=p.geometry,v=page.getViewport({scale:1});
      if(Math.abs(v.width-w)>2||Math.abs(v.height-h)>2)throw Error('PDF page size has changed');
      const scale=p.el.getBoundingClientRect().width/v.width;
      const dpi=Math.min(2.8,Math.max(1.55,scale*devicePixelRatio*1.2),Math.sqrt(3800000/(w*h)));
      const view=page.getViewport({scale:dpi}),canvas=document.createElement('canvas');
      canvas.width=Math.ceil(view.width);canvas.height=Math.ceil(view.height);
      canvas.setAttribute('aria-hidden','true');
      const ctx=canvas.getContext('2d',{alpha:false});
      p.task=page.render({canvasContext:ctx,viewport:view});
      await p.task.promise;
      if(p.serial!==serial)return;
      const words=document.createElement('div');
      words.className='textLayer';
      p.media.replaceChildren(canvas,words);p.wait.hidden=true;
      try{
        p.layer=new api.TextLayer({textContentSource:page.streamTextContent(),container:words,viewport:page.getViewport({scale})});
        await p.layer.render();
      }catch(e){if(p.serial===serial) words.remove()}
    }catch(err){
      if(p.serial!==serial||err.name==='RenderingCancelledException')return;
      nativePage(p);
    }
  }
  async function openFile(bytes,local=false){
    const buffer=await crypto.subtle.digest('SHA-256',bytes);
    const digest=[...new Uint8Array(buffer)].map(v=>v.toString(16).padStart(2,'0')).join('');
    if(digest!==P.original.digest){
      if(!local && P.editionURL){
        const exact=await fetch(P.editionURL,{credentials:'omit',referrerPolicy:'no-referrer'});
        if(exact.ok)return openFile(await exact.arrayBuffer(),true);
      }
      throw Error('Please select the linked edition so that the annotations line up.');
    }
    const pdf=await api.getDocument({data:bytes,isEvalSupported:false,enableXfa:false,useWasm:false,
       standardFontDataUrl:new URL('../assets/pdfjs/standard_fonts/',document.baseURI).href}).promise;
    if(pdf.numPages!==pages.length+(P.native?1:0)){
      await pdf.destroy();throw Error('The pagination differs from the annotated edition.');
    }
    const old=source;source=pdf;useNative=false;status.hidden=true;
    if(old)old.destroy();
    for(const p of active)paintPage(p);
  }
  // Static HTML checkers can exercise the sidebar without a layout engine.
  if(!window.IntersectionObserver||!window.fetch)return;
  const library=import('../pdfjs/pdf.min.mjs').then(lib=>{
    api=lib;lib.GlobalWorkerOptions.workerSrc=new URL('../assets/pdfjs/pdf.worker.min.mjs',document.baseURI).href;
  });
  $('local-pdf').onchange=async e=>{
    const f=e.target.files[0];if(!f)return;
    try{
      await library;await openFile(await f.arrayBuffer(),true);
      $('file-status').textContent='Original edition opened on this device.';
      navigate(lastPage);
    }catch(err){$('file-status').textContent=err.message}
  };
  resize(false);
  // History restoration can reinstate a previous viewport's horizontal offset.
  window.addEventListener('pageshow',()=>requestAnimationFrame(()=>{
    if(zoom || !fitText)return;
    for(const p of pages)p.scroll.scrollLeft=(p.el.clientWidth-p.scroll.clientWidth)/2;
  }),{once:true});
  const observer=new IntersectionObserver(events=>{
    for(const e of events){
      const pg=pages[+e.target.dataset.page-1];
      if(e.isIntersecting)want(pg);else release(pg);
    }
  },{rootMargin:'80% 0px'});
  pages.forEach(p=>observer.observe(p.leaf));
  want(pages[0]);
  if(!useNative){
    const request=fetch(P.sourceURL,{credentials:'omit',referrerPolicy:'no-referrer'}).then(res=>{
      if(!res.ok)throw Error('Cannot open PDF');return res.arrayBuffer();
    });
    Promise.all([library,request]).then(([,bytes])=>openFile(bytes)).catch(()=>{
      if(source)return;
      useNative=true;
      for(const p of active)paintPage(p);
      report('Using your browser’s PDF viewer. If the page does not display, open the same PDF from your device.');
    });
  } else if(!nativeOK||navigator.maxTouchPoints>1){
    report('On devices that show just the first page, open the original PDF from your device for all pages.');
  }
})();
