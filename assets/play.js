// The moving pictures on the overview page. assets/films/list.js names all the films, and each film is
// loaded only when it is its turn. They play one after another until the visitor uses a control.
(() => {
'use strict';
const {K: {mod}, FILMS, LIST, player, node} = window.films;
const OLD = {clock: 'opac-001', signs: 'opac-038', folds: 'other-01', sunflowers: 'other-13', shadows: 'opac-018'};  // names in older links
const LOOK = {'Solved or disproved': 'done', 'Partly solved': 'part', 'Still open': 'open', 'Proof not yet confirmed': 'claim'};
const waiting = {};
const load = ({id, file}) => waiting[id] ??= FILMS[id] ? Promise.resolve() : new Promise((done, fail) => { const s = node('script', {src: file}, document.head); s.onload = done; s.onerror = () => { delete waiting[id]; fail(); }; });
window.playground = function () {
  const root = node('section', {class: 'play', 'aria-label': 'Problems and solutions in motion'});
  const head = node('div', {class: 'play-head'}, root);
  const back = node('button', {type: 'button', class: 'play-turn', 'aria-label': 'Previous animation'}, head, '←');
  const middle = node('div', {}, head), title = node('h2', {'aria-live': 'polite'}, middle);
  const next = node('button', {type: 'button', class: 'play-turn', 'aria-label': 'Next animation'}, head, '→');
  const panel = node('div', {class: 'play-panel'}, root), still = window.matchMedia?.('(prefers-reduced-motion: reduce)').matches;
  // One numbered circle for every film, a row for each collection. The colour says where the problem stands today.
  const map = node('nav', {class: 'play-map', 'aria-label': 'All animations'}, root), dots = {}, here = LIST.map(f => f.kind);
  for (const set of new Set(LIST.map(f => f.source.split('-')[0]))) {
    const row = node('div', {class: 'play-dots'}, map); node('b', {}, row, set);
    LIST.forEach((f, i) => { const [a, n] = f.source.split('-'); if (a === set) (dots[f.id] = node('button', {type: 'button', class: 'dot ' + LOOK[f.kind], title: f.name, 'aria-label': f.source + ', ' + f.name + ', ' + f.kind}, row, String(+n))).onclick = () => { if (panel.getBoundingClientRect().top < 0) root.scrollIntoView({behavior: still ? 'auto' : 'smooth'}); return choose(i); }; });
  }
  const key = node('p', {class: 'play-key'}, map); for (const kind of Object.keys(LOOK)) if (here.includes(kind)) { const k = node('span', {}, key); node('i', {class: 'dot ' + LOOK[kind]}, k); node('span', {}, k, kind); }
  const ask = new URLSearchParams(location.search), wanted = LIST.findIndex(f => f.id === (OLD[ask.get('play')] || ask.get('play'))), now = new Date();
  // Films play in turn by themselves only until a visitor uses any control, and never with reduced motion.
  let index = wanted >= 0 ? wanted : Math.floor(Date.UTC(now.getFullYear(), now.getMonth(), now.getDate()) / 864e5) % LIST.length, free = !still && !ask.get('t'), seen = false, wait = 0, film = null, call = 0;
  root.addEventListener('touched', () => { free = false; clearTimeout(wait); });
  function turn(i, start, at = 0) {
    film?.run(false); clearTimeout(wait); index = mod(i, LIST.length); const f = LIST[index], mine = ++call;
    title.textContent = f.name; for (const id in dots) dots[id].setAttribute('aria-pressed', id === f.id); panel.setAttribute('aria-label', f.name);
    return load(f).then(() => {
      if (mine !== call) return;
      panel.replaceChildren(); film = player(panel, FILMS[f.id], {href: '/problems/' + f.id + '.html', source: f.source, ended: () => { if (free) wait = setTimeout(() => { if (free && seen) turn(index + 1, true); }, 2500); }});
      if (at) film.seek(at); if (start || free && seen) film.run(true);
      if (free) load(LIST[mod(index + 1, LIST.length)]).catch(() => {});       // the next one in the row is ready in time
    }, () => { if (mine === call) { panel.replaceChildren(); node('p', {class: 'play-words'}, panel, 'This animation did not load. Please try another one.'); } });
  }
  const choose = i => { free = false; return turn(i, !still); };
  back.onclick = () => choose(index - 1); next.onclick = () => choose(index + 1);
  root.ready = turn(index, false, +ask.get('t') || 0);
  // Play only while the film is on the screen.
  if ('IntersectionObserver' in window) new IntersectionObserver(es => { seen = es[es.length - 1].isIntersecting; if (free) film?.run(seen); else if (!seen) film?.run(false); }, {threshold: .35}).observe(panel);
  return root;
};
})();
