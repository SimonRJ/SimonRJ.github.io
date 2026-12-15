(() => {
  'use strict';
  const select = s => document.querySelector(s);
  const buttons = Array.from(document.querySelectorAll('[data-filter]'));
  const lists = Array.from(document.querySelectorAll('.collection'));
  const search = select('#search');
  const normal = text => text.toLowerCase().normalize('NFD').replace(/[\u0300-\u036f]/g,'').replace(/[^\p{L}\p{N}]+/gu,' ').trim();
  const all = Array.from(document.querySelectorAll('[data-series]')).map(row => ({
    row, id: normal(row.querySelector('.id').textContent).replace(/ 0*/, ''),
    words: normal(row.textContent+' '+row.dataset.words)
  }));
  let mode = 'all';
  function show() {
    const input = normal(search.value);
    const code = input.match(/^(opac|stanley)?\s*0*(\d+)$/);
    const terms = input.split(/ +/);
    let number = 0;
    for (const item of all) {
      const row = item.row;
      const allowed = mode==='all' || mode===row.dataset.series || (mode==='proof' && row.dataset.proof==='1');
      const match = code ? item.id===(code[1] || row.dataset.series.toLowerCase())+code[2] : terms.every(t=>item.words.includes(t));
      row.hidden = !(allowed && match);
      if(!row.hidden) number++;
    }
    lists.forEach(section=>section.hidden=!section.querySelector('li:not([hidden])'));
    buttons.forEach(b=>b.setAttribute('aria-pressed', String(mode===b.dataset.filter)));
    select('#count').textContent = number+' problem'+(number===1?'':'s');
    select('#none').hidden = number!==0;
  }
  buttons.forEach(b=>b.addEventListener('click',()=>{mode=b.dataset.filter;show();}));
  select('#none button').addEventListener('click',()=>{mode='all';search.value='';show();search.focus();});
  search.addEventListener('input',show);
  window.addEventListener('pageshow',show);
  show();
  select('.toolbar').hidden=false;
})();
