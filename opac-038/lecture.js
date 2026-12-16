(() => {
  'use strict';
  const host = document.querySelector('.lecture');
  if (!host) return;
  const get = s => host.querySelector(s);
  const player = get('#lecture-video'), chapters = get('#lc-chapters');
  const jumps = [...chapters.querySelectorAll('[data-start]')];
  const transcript = get('#transcript'), scroll = get('.lc-scroll'), search = get('.lc-search');
  const cues = [...transcript.querySelectorAll('.lc-cue')];
  const views = get('.lc-views'), [chap, text] = views.querySelectorAll('button');
  const copy = get('.lc-copy'), status = get('.lc-message'), urlField = get('.lc-url');
  const field = get('.lc-search input'), info = get('.lc-search [role=status]');
  const end = 1607.8;
  const pad = n => String(n).padStart(2,'0');
  const stamp = t => pad(Math.floor(t/60))+':'+pad(Math.floor(t%60));
  function message(s) { status.textContent=s; status.hidden=!s; }
  function showTranscript(on) {
    chap.setAttribute('aria-pressed', String(!on));
    text.setAttribute('aria-pressed', String(on));
    chapters.hidden=on;
    transcript.hidden=!on;
  }
  function current(list,t) {
    let pos=0;
    while (pos+1<list.length && Number(list[pos+1].dataset.start)<=t+.001) pos++;
    return list[pos];
  }
  function mark(prev,next) {
    if (prev!==next) {
      if (prev) prev.removeAttribute('aria-current');
      next.setAttribute('aria-current','time');
    }
    return next;
  }
  let prevCue,prevChapter,pending=null;
  function update() {
    const t = pending ?? player.currentTime;
    prevCue=mark(prevCue,current(cues,t));
    prevChapter=mark(prevChapter,current(jumps,t));
    copy.querySelector('span').textContent='Copy link at '+stamp(t);
  }
  function findCurrent() {
    if(!prevCue || field.value.trim()) return;
    const p=prevCue.getBoundingClientRect(), panel=scroll.getBoundingClientRect();
    scroll.scrollTop+=p.top-panel.top-Math.max(0,(panel.height-p.height)/2);
  }
  const clean=s=>s.normalize('NFD').replace(/[\u0300-\u036f]/g,'').toLowerCase().trim();
  const groups=[...transcript.querySelectorAll('.lc-scene')].map(section=>({
    section,title:clean(section.querySelector('h3').textContent),
    rows:[...section.querySelectorAll('p')].map(node=>{
      const target=node.querySelector('span'), raw=target.textContent;
      return {node,target,raw,normal:clean(raw),time:node.querySelector('time').textContent};
    })
  }));
  function filter() {
    const value=clean(field.value);
    let count=0;
    for(const {section,title,rows} of groups) {
      let hits=0;
      for(const {node,target,raw,normal,time} of rows) {
        const pos=normal.indexOf(value);
        const visible=pos>=0 || title.includes(value) || time.includes(value);
        node.hidden=!visible;
        if (!visible) continue;
        if (value && pos>=0) {
          const mark=document.createElement('mark');
          mark.textContent=raw.slice(pos,pos+value.length);
          target.replaceChildren(raw.slice(0,pos),mark,raw.slice(pos+value.length));
        } else target.textContent=raw;
        hits++;
      }
      section.hidden=!hits;
      count+=hits;
    }
    info.textContent=value?count+(count===1?' match':' matches'):'Choose a passage to play it.';
    get('.lc-empty').hidden=count>0;
    scroll.scrollTop=0;
  }
  function link(t) {
    const url=new URL(location.href);
    url.searchParams.delete('t');
    url.searchParams.delete('chapter');
    url.hash='t='+Number(t.toFixed(3));
    return url.href;
  }
  function seek(t,play) {
    if (!Number.isFinite(t) || t<0 || t>=end) return;
    message('');
    urlField.hidden=true;
    pending=t;
    update();
    if (player.readyState>=1) {
      player.currentTime=t;
      pending=null;
    } else {
      if(player.preload==='none') player.preload='metadata';
      if(player.networkState===0 && player.getAttribute('src')) player.load();
    }
    if(play) {
      const action=player.play();
      if (action) action.catch(err=>{
        if (err.name!=='AbortError') message('Press play to start at '+stamp(t)+'.');
      });
      const rect=player.getBoundingClientRect();
      if (rect.top<0 || rect.bottom>innerHeight) player.scrollIntoView({block:'start'});
    }
  }
  function route() {
    const hash=location.hash.slice(1);
    const q=new URLSearchParams(location.search);
    if(hash==='transcript') {
      showTranscript(true);
      transcript.scrollIntoView({block:'nearest'});
      return;
    }
    const ch=Number(hash.match(/^chapter-(\d+)$/)?.[1] ?? q.get('chapter'));
    const val=hash.match(/^t=([0-9:.]+)$/)?.[1] ?? q.get('t');
    if(val && /^\d+(?::\d+){0,2}(?:\.\d+)?$/.test(val)){
      seek(val.split(':').reduce((a,n)=>60*a+Number(n),0),false);
    } else if (jumps[ch-1]) seek(Number(jumps[ch-1].dataset.start),false);
  }
  player.addEventListener('loadedmetadata',()=>{
    if (pending!==null) {
      player.currentTime=pending;
      pending=null;
    }
    update();
  });
  player.addEventListener('timeupdate',update);
  player.addEventListener('seeked',update);
  player.addEventListener('playing',()=>message(''));
  for(const a of host.querySelectorAll('[data-start]')) {
    a.href=link(Number(a.dataset.start));
    a.addEventListener('click',event=>{
      if(event.ctrlKey||event.shiftKey||event.metaKey||event.altKey||event.button!==0)return;
      event.preventDefault();
      const t=Number(a.dataset.start);
      try{history.replaceState(history.state,'',link(t));}catch{}
      seek(t,true);
    });
  }
  chap.addEventListener('click',()=>showTranscript(false));
  text.addEventListener('click',()=>{showTranscript(true);findCurrent();});
  field.addEventListener('input',filter);
  search.querySelector('button').addEventListener('click',()=>{
    field.value='';
    filter();
    findCurrent();
    prevCue.focus({preventScroll:true});
  });
  copy.addEventListener('click',async()=>{
    const t=pending ?? player.currentTime, target=link(t>=end?end-.001:t);
    try {
      await navigator.clipboard.writeText(target);
      urlField.hidden=true;
      message('Link copied for '+stamp(t)+'.');
    } catch {
      urlField.value=target;
      urlField.hidden=false;
      urlField.select();
      message('Copy the selected link for '+stamp(t)+'.');
    }
  });
  get('.lc-panel').append(transcript);
  showTranscript(false);
  views.hidden=search.hidden=copy.hidden=false;
  host.classList.add('lc-ready');
  update();
  addEventListener('hashchange',route);
  route();
})();

