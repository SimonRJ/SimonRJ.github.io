(() => {
  'use strict';
  const $=s=>document.querySelector(s), all=s=>[...document.querySelectorAll(s)];
  const url=new URL(location.href), directory=$('#directory');
  const root=!location.pathname.includes('/problems/');
  const prior=['guide-038','argument','verification','commands','standard','sign','trivial'];
  function fragment(){
    const hash=location.hash.slice(1);
    if(directory && prior.includes(hash)){
      location.replace(new URL((root?'problems/':'')+'opac-038.html#'+hash,location.href));
      return;
    }
    const target=document.getElementById(hash);
    if(target){
      const fold=target.closest('details');
      if(fold){fold.open=true;requestAnimationFrame(()=>target.scrollIntoView())}
    }
    if(!directory)return;
    if(['stanley','opac'].includes(hash)){
      $('.filters [data-filter="'+hash+'"]').click();
      directory.scrollIntoView();
    }
    const parts={papers:'paper',slides:'slides',proofs:'lean',explainers:'video'};
    if(target && Object.hasOwn(parts,hash)) {
      $('.library button[data-kind="'+parts[hash]+'"]').click();
      $('#library').scrollIntoView();
    }
    all('.mast nav a').forEach(a=>a.classList.toggle('on',a.hash==='#'+(hash==='about'?'about':hash==='library'||Object.hasOwn(parts,hash)?'library':'directory')));
  }
  if(directory){
    const toolbar=$('.toolbar');
    const condense=()=>toolbar.classList.toggle('docked',directory.getBoundingClientRect().top < -12);
    window.addEventListener('scroll',condense,{passive:true});
    condense();
    const input=$('#search'), select=$('#topic'), choices=all('[data-filter]');
    const strip=s=>s.normalize('NFKD').toLowerCase().replace(/[\u0300-\u036f]/g,'').replace(/[’']/g,'').replace(/[^a-z0-9α-ω]+/g,' ').trim();
    const items=all('.list li').map(row=>({row,words:strip(row.dataset.index)}));
    let type=url.searchParams.get('collection')||'all';
    if(!choices.some(b=>b.dataset.filter===type)) type='all';
    select.value=url.searchParams.get('topic')||'';
    if(select.selectedIndex<0)select.value='';
    input.value=url.searchParams.get('q')||'';
    function filter(change){
      const tokens=strip(input.value).replace(/\b(opac|stanley)\s*(\d+)\b/g,'$1 $2').split(' ').filter(Boolean);
      let count=0;
      for(const {row,words} of items){
        const d=row.dataset;
        const match=(type==='all'||type===d.series||(type==='lean'&&d.proof==='1'))&&(!select.value||select.value===d.topic)
          &&tokens.every(q=>['opac','stanley'].includes(q)?d.series===q:/^\d+$/.test(q)&&Number(q)<=38 ? Number(d.number)===Number(q) : words.includes(q));
        row.hidden=!match;
        if(match)count++;
      }
      choices.forEach(b=>b.setAttribute('aria-pressed',String(b.dataset.filter===type)));
      $('#none').hidden=count!==0;
      $('.list').hidden=count===0;
      $('#found').textContent=count+(count===1?' problem':' problems');
      $('.matches').hidden=!(input.value||select.value||type!=='all');
      if(change){
        if(directory.getBoundingClientRect().top<0)directory.scrollIntoView();
        const p=new URL(location.href);
        if(['#stanley','#opac'].includes(p.hash))p.hash='directory';
        for(const [k,v] of Object.entries({collection:type==='all'?'':type,q:input.value,topic:select.value})){
          if(v)p.searchParams.set(k,v);else p.searchParams.delete(k);
        }
        history.replaceState(null,'',p);
      }
      try{sessionStorage.setItem('math-directory',location.pathname+location.search+'#directory')}catch{}
    }
    input.addEventListener('input',()=>filter(true));
    select.onchange=()=>filter(true);
    choices.forEach(b=>b.onclick=()=>{type=b.dataset.filter;filter(true)});
    $('#clear').onclick=()=>{input.value=select.value='';type='all';filter(true);input.focus()};
    document.addEventListener('keydown',e=>{
      if(e.key==='/'&&!e.ctrlKey&&!e.metaKey&&!e.altKey&&!$('dialog[open]')&&!e.target.matches('input,textarea,select')){
        e.preventDefault();input.focus();input.select();
      }
    });
    filter(false);
  }else if($('.return')){
    try{
      const prev=sessionStorage.getItem('math-directory');
      if(prev&&document.referrer&&new URL(document.referrer).origin===location.origin){
        const p=new URL(prev,location.href);
        if(p.origin===location.origin && /^\/(problems\/)?(index\.html)?$/.test(p.pathname))$('.return').href=p;
      }
    }catch{}
  }
  all('.library button[data-kind]').forEach(b=>b.onclick=()=>{
    all('.library button[data-kind]').forEach(c=>c.setAttribute('aria-pressed',String(b===c)));
    all('.library .resource').forEach(c=>c.hidden=b.dataset.kind!=='all'&&b.dataset.kind!==c.dataset.kind);
  });
  function copy(btn,value,box){
    const label=btn.textContent;
    Promise.resolve().then(()=>navigator.clipboard.writeText(value)).then(()=>{btn.textContent='Copied'}).catch(()=>{
      if(box.select)box.select();else{const r=document.createRange();r.selectNodeContents(box);getSelection().removeAllRanges();getSelection().addRange(r)}
      btn.textContent='Selected for copying';
    }).finally(()=>setTimeout(()=>{btn.textContent=label},2400));
  }
  all('[data-copy]').forEach(b=>{
    b.hidden=false; const source=document.getElementById(b.dataset.copy);
    b.onclick=()=>copy(b,source.textContent,source);
  });
  const dialog=$('#cite');
  dialog.onclick=e=>{
    const r=dialog.getBoundingClientRect();
    if(e.target===dialog && (e.clientX<r.left || e.clientX>r.right || e.clientY<r.top || e.clientY>r.bottom))dialog.close();
  };
  all('.cite').forEach(b=>b.onclick=()=>{
    const key=b.dataset.work;
    const [title,medium,path,kind]=window.works[key];
    const link=new URL(path,'https://simonrj.github.io/').href;
    const doi=key==='paper'?'10.5281/zenodo.25224583':'';
    const fields={author:'Watts, Simon',title:'{'+title+'}',year:2026,howpublished:medium,url:link};
    if(doi)Object.assign(fields,{doi,publisher:'Zenodo'});
    const vals=[
      'Watts, Simon (2026). '+title+'. '+medium+'. '+link,
      '@misc{Watts2026'+key+',\n'+Object.entries(fields).map(([k,v])=>'  '+k+' = {'+v+'}').join(',\n')+'\n}',
      ['TY  - '+kind,'AU  - Watts, Simon','TI  - '+title,'PY  - 2026',doi?'DO  - '+doi:'','UR  - '+link,'ER  - '].filter(Boolean).join('\n')];
    $('#ct').innerHTML='<div class="filters" role="group" aria-label="Citation style"><button>Text</button><button>BibTeX</button><button>RIS</button></div><textarea aria-label="Citation" readonly></textarea><p></p><div class="actions"><button class="btn primary">Copy</button><a class="btn">Download</a></div>';
    const note=$('#ct p'),area=$('#ct textarea'),download=$('#ct a');
    note.textContent=['note','stable','colour'].includes(key)?'For the original examples, cite Prajapati and Matherne–Morales.':key==='iris'?'This lecture is separate from the archived preprint.':'';
    const formats=all('#ct .filters button');
    formats.forEach((f,i)=>f.onclick=()=>{
      formats.forEach((c,j)=>c.setAttribute('aria-pressed',String(i===j)));
      area.value=vals[i];download.download='Watts-2026-'+key+'.'+['txt','bib','ris'][i];
      download.href='data:text/plain;charset=utf-8,'+encodeURIComponent(area.value+'\n');
    });
    formats[0].click();$('#ct .primary').onclick=e=>copy(e.currentTarget,area.value,area);
    dialog.showModal();
  });
  fragment();window.addEventListener('hashchange',fragment);
})();

