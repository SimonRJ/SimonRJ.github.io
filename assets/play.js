// The moving pictures on the overview page. assets/films/list.js names all the films, and each film is
// loaded only when it is its turn. They play one after another until the visitor uses a control.
(() => {
'use strict';
const {K: {mod}, FILMS, LIST, player, node} = window.films;
const OLD = {clock: 'opac-001', signs: 'opac-038', folds: 'other-01', sunflowers: 'other-13', shadows: 'opac-018'};  // names in older links
const waiting = {};
const load = ({id, file}) => waiting[id] ??= FILMS[id] ? Promise.resolve() : new Promise((done, fail) => { const s = node('script', {src: file}, document.head); s.onload = done; s.onerror = () => { delete waiting[id]; fail(); }; });
window.playground = function () {
  const root = node('section', {class: 'play', 'aria-label': 'Problems and solutions in motion'});
  const head = node('div', {class: 'play-head'}, root);
  const back = node('button', {type: 'button', class: 'play-turn', 'aria-label': 'Previous animation'}, head, '←');
  const middle = node('div', {}, head), title = node('h2', {'aria-live': 'polite'}, middle);
  const next = node('button', {type: 'button', class: 'play-turn', 'aria-label': 'Next animation'}, head, '→');
  // The list of all films, sorted by where the problem stands today.
  const menu = node('label', {class: 'play-menu'}, middle, 'Choose from ' + LIST.length + ' animations ▾'), pick = node('select', {'aria-label': 'Choose an animation'}, menu);
  for (const kind of ['Solved or disproved', 'Partly solved', 'Still open', 'Proof not yet confirmed']) {
    const some = LIST.filter(f => f.kind === kind); if (!some.length) continue;
    const group = node('optgroup', {label: kind + ' (' + some.length + ')'}, pick); some.forEach(f => node('option', {value: f.id}, group, f.source + ' · ' + f.name));
  }
  const panel = node('div', {class: 'play-panel'}, root), still = window.matchMedia?.('(prefers-reduced-motion: reduce)').matches;
  const ask = new URLSearchParams(location.search), wanted = LIST.findIndex(f => f.id === (OLD[ask.get('play')] || ask.get('play'))), now = new Date();
  // Films play in turn by themselves only until a visitor uses any control, and never with reduced motion.
  let index = wanted >= 0 ? wanted : Math.floor(Date.UTC(now.getFullYear(), now.getMonth(), now.getDate()) / 864e5) % LIST.length, free = !still && !ask.get('t'), seen = false, wait = 0, film = null, call = 0;
  root.addEventListener('touched', () => { free = false; clearTimeout(wait); });
  function turn(i, start, at = 0) {
    film?.run(false); clearTimeout(wait); index = mod(i, LIST.length); const f = LIST[index], mine = ++call;
    title.textContent = f.name; pick.value = f.id; panel.setAttribute('aria-label', f.name);
    return load(f).then(() => {
      if (mine !== call) return;
      panel.replaceChildren(); film = player(panel, FILMS[f.id], {href: '/problems/' + f.id + '.html', source: f.source, ended: () => { if (free) wait = setTimeout(() => { if (free && seen) turn(index + 1, true); }, 2500); }});
      if (at) film.seek(at); if (start || free && seen) film.run(true);
      if (free) load(LIST[mod(index + 1, LIST.length)]).catch(() => {});       // the next one in the row is ready in time
    }, () => { if (mine === call) { panel.replaceChildren(); node('p', {class: 'play-words'}, panel, 'This animation did not load. Please try another one.'); } });
  }
  const choose = i => { free = false; return turn(i, !still); };
  back.onclick = () => choose(index - 1); next.onclick = () => choose(index + 1);
  pick.onchange = () => choose(LIST.findIndex(f => f.id === pick.value));
  root.ready = turn(index, false, +ask.get('t') || 0);
  // Play only while the section is on the screen.
  if ('IntersectionObserver' in window) new IntersectionObserver(es => { seen = es[es.length - 1].isIntersecting; if (free) film?.run(seen); else if (!seen) film?.run(false); }, {threshold: .35}).observe(root);
  return root;
};
})();
