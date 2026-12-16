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
    const input=$('#search'), select=$('#topic'), status=$('#status-filter'), choices=all('[data-filter]');
    const strip=s=>s.normalize('NFKD').toLowerCase().replace(/[\u0300-\u036f]/g,'').replace(/[’']/g,'').replace(/[^\p{L}\p{N}]+/gu,' ').trim();
    const items=all('.list li').map(row=>({row,words:strip(row.dataset.index)}));
    const rowsPerPage=10, paging=$('.pager'), previous=$('#prev-page'), next=$('#next-page'), toggle=$('#display-all');
    let type=url.searchParams.get('collection')||'all';
    let page=Math.max(1,parseInt(url.searchParams.get('page'),10)||1);
    let showAll=url.searchParams.get('page')==='all';
    if(!choices.some(b=>b.dataset.filter===type)) type='all';
    for(const [el,key] of [[select,'topic'],[status,'status']]){
      el.value=url.searchParams.get(key)||'';
      if(el.selectedIndex<0) el.value='';
    }
    input.value=url.searchParams.get('q')||'';
    const matchMath=value=>!status.value||value===status.value||
      (status.value==='open'&&['Open','Partial'].includes(value))||
      (status.value==='resolved'&&['Solved','Disproved'].includes(value));
    function show(update=false,reset=true){
      if(update&&reset)page=1;
      const tokens=strip(input.value).replace(/\b(opac|stanley)\s*(\d+)\b/g,'$1 $2').split(' ').filter(Boolean);
      const matches=items.filter(({row,words})=>{
        const d=row.dataset;
        return (type==='all'||type===d.series||(type==='lean'&&d.proof==='1'))&&(!select.value||select.value===d.topic)&&matchMath(d.status)
          && tokens.every(q=>['opac','stanley'].includes(q)?d.series===q:/^\d+$/.test(q)&&Number(q)<=38 ? Number(d.number)===Number(q) : words.includes(q));
      });
      const n=matches.length,last=Math.max(1,Math.ceil(n/rowsPerPage));
      page=Math.min(page,last);
      const start=showAll?0:(page-1)*rowsPerPage,stop=showAll?n:Math.min(start+rowsPerPage,n);
      const display=new Set(matches.slice(start,stop));
      for(const item of items)item.row.hidden=!display.has(item);
      choices.forEach(b=>b.setAttribute('aria-pressed',String(b.dataset.filter===type)));
      $('#none').hidden=n!==0;
      $('.results').hidden=n===0;
      $('#found').textContent=n+(n===1?' problem':' problems');
      $('.matches').hidden=!(input.value||select.value||status.value||type!=='all');
      paging.hidden=n<=rowsPerPage;
      previous.disabled=page<=1;next.disabled=page>=last;
      $('.steps-nav').hidden=showAll;
      $('#range').textContent=showAll?'All '+n+' problems':(start+1)+'–'+stop+' of '+n;
      $('#page-label').textContent='Page '+page+' of '+last;
      toggle.textContent=showAll?'Show 10 per page':'Show all '+n;
      const currentURL=new URL(location.href);
      if(update){
        if(directory.getBoundingClientRect().top<0)directory.scrollIntoView({block:'start'});
        if(['#stanley','#opac','#library','#about','#papers','#proofs','#slides','#explainers'].includes(currentURL.hash)||!reset)currentURL.hash='directory';
        for(const [k,v] of Object.entries({collection:type==='all'?'':type,q:input.value,topic:select.value,status:status.value,page:showAll?'all':page>1?page:''})){
          if(v)currentURL.searchParams.set(k,v);else currentURL.searchParams.delete(k);
        }
        history.replaceState(null,'',currentURL);
        all('.mast nav a').forEach(a=>a.classList.toggle('on',a.hash==='#directory'));
      }
      try{sessionStorage.setItem('math-directory',location.pathname+location.search+'#directory')}catch{}
    }
    function turn(delta){
      page+=delta;
      show(true,false);
      const link=$('.list li:not([hidden]) .problem');
      if(link)link.focus({preventScroll:true});
      directory.scrollIntoView({block:'start'});
    }
    previous.onclick=()=>turn(-1);
    next.onclick=()=>turn(1);
    toggle.onclick=()=>{showAll=!showAll;page=1;turn(0)};
    input.addEventListener('input',()=>show(true));
    select.onchange=status.onchange=()=>show(true);
    choices.forEach(b=>b.onclick=()=>{type=b.dataset.filter;show(true)});
    $('#clear').onclick=()=>{input.value=select.value=status.value='';type='all';page=1;show(true);input.focus()};
    document.addEventListener('keydown',e=>{
      if(e.key==='/'&&!e.ctrlKey&&!e.metaKey&&!e.altKey&&!$('dialog[open]')&&!e.target.matches('input,textarea,select')){
        e.preventDefault();input.focus();input.select();
      }
    });
    show();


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
    const shelf=$('.library .shelf');
    const list=all('.library .resource');
    list.forEach(c=>{c.hidden=b.dataset.kind!=='all'&&b.dataset.kind!==c.dataset.kind;c.classList.remove('last-visible')});
    const shown=list.filter(c=>!c.hidden);
    shelf.classList.toggle('one-left',shown.length%2===1);
    if(shown.length)shown.at(-1).classList.add('last-visible');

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

