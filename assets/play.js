// The moving pictures on the overview page. assets/films/list.js names all the films, and each film is
// loaded only when it is its turn. They play one after another until the visitor uses a control.
(() => {
'use strict';
const {K: {mod}, FILMS, LIST, player, onStage, node} = window.films;
const OLD = {clock: 'opac-001', signs: 'opac-038', folds: 'other-01', sunflowers: 'other-13', shadows: 'opac-018'};  // names in older links
const LOOK = {'Solved or disproved': 'done', 'Partly solved': 'part', 'Still open': 'open', 'Proof not yet confirmed': 'claim'};
const waiting = {};
const load = ({id, file}) => waiting[id] ??= FILMS[id] ? Promise.resolve() : new Promise((done, fail) => { const s = node('script', {src: file}, document.head); s.onload = done; s.onerror = () => { delete waiting[id]; fail(); }; });
window.playground = function () {
  const root = node('section', {class: 'play play-stage', 'aria-label': 'Problems and solutions in motion'});
  // On the left the film, with its title above it. On the right (below it on a phone) the problems to choose from.
  const view = node('div', {class: 'play-view'}, root), head = node('div', {class: 'play-head'}, view);
  const middle = node('div', {}, head), tag = node('p', {class: 'play-tag'}, middle), title = node('h2', {'aria-live': 'polite'}, middle);
  const turns = node('div', {class: 'play-turns'}, head);
  const back = node('button', {type: 'button', class: 'play-turn', 'aria-label': 'Previous animation'}, turns, '←');
  const next = node('button', {type: 'button', class: 'play-turn', 'aria-label': 'Next animation'}, turns, '→');
  const panel = node('div', {class: 'play-panel'}, view), still = window.matchMedia?.('(prefers-reduced-motion: reduce)').matches;
  // One numbered circle for every film, with a tab for each collection. The colour says where the problem stands today.
  node('h3', {class: 'play-choose'}, root, 'Choose a problem');
  const map = node('nav', {class: 'play-map', 'aria-label': 'All animations'}, root), dots = {}, here = LIST.map(f => f.kind), rows = {}, tabs = {};
  const bar = node('div', {class: 'play-tabs', role: 'group', 'aria-label': 'Collection'}, map), setOf = f => f.source.split('-')[0], SETS = {SS: 'Simon’s Six'};
  const open = set => { for (const s in rows) { rows[s].hidden = s !== set; tabs[s].setAttribute('aria-pressed', String(s === set)); } };
  for (const set of new Set(LIST.map(setOf))) {
    const row = rows[set] = node('div', {class: 'play-dots', role: 'group', 'aria-label': (SETS[set] || set) + ' problems'}, map), tab = tabs[set] = node('button', {type: 'button'}, bar, SETS[set] || set);
    node('small', {}, tab, String(LIST.filter(f => setOf(f) === set).length)); tab.onclick = () => open(set);
    LIST.forEach((f, i) => { const [a, n] = f.source.split('-'); if (a === set) (dots[f.id] = node('button', {type: 'button', class: 'dot ' + LOOK[f.kind], title: f.source + ' · ' + f.name, 'aria-label': f.source + ', ' + f.name + ', ' + f.kind}, row, String(+n))).onclick = () => { if (panel.getBoundingClientRect().top < 0) root.scrollIntoView({behavior: still ? 'auto' : 'smooth'}); return choose(i); }; });
  }
  const key = node('p', {class: 'play-key'}, map); for (const kind of Object.keys(LOOK)) if (here.includes(kind)) { const k = node('span', {}, key); node('i', {class: 'dot ' + LOOK[kind]}, k); node('span', {}, k, kind); }
  // OPAC-001 opens first, unless the address asks for another film.
  const ask = new URLSearchParams(location.search), place = id => LIST.findIndex(f => f.id === id), wanted = place(OLD[ask.get('play')] || ask.get('play'));
  // Films play in turn by themselves only until a visitor uses any control, and never with reduced motion.
  let index = wanted >= 0 ? wanted : place('opac-001'), free = !still && !ask.get('t'), seen = false, wait = 0, film = null, call = 0;
  root.addEventListener('touched', () => { free = false; clearTimeout(wait); });
  function turn(i, start, at = 0) {
    film?.run(false); clearTimeout(wait); index = mod(i, LIST.length); const f = LIST[index], mine = ++call;
    title.textContent = f.name; tag.replaceChildren(); node('i', {class: 'dot ' + LOOK[f.kind]}, tag); node('span', {}, tag, f.source + ' · ' + f.kind); open(setOf(f)); for (const id in dots) dots[id].setAttribute('aria-pressed', id === f.id); panel.setAttribute('aria-label', f.name);
    return load(f).then(() => {
      if (mine !== call) return;
      panel.replaceChildren(); film = (FILMS[f.id].stage ? onStage : player)(panel, FILMS[f.id], {touched: () => panel.dispatchEvent(new Event('touched', {bubbles: true})), href: f.page || '/problems/' + f.id + '.html', source: 'Open ' + f.source, fine: 3, ended: () => { if (free) wait = setTimeout(() => { if (free && seen) turn(index + 1, true); }, 2500); }});
      if (at) film.seek(at); if (start || free && seen) film.run(true);
      if (free) load(LIST[mod(index + 1, LIST.length)]).catch(() => {});       // the next one in the row is ready in time
    }, () => { if (mine === call) { panel.replaceChildren(); node('p', {class: 'play-words'}, panel, 'This animation did not load. Please try another one.'); } });
  }
  const choose = i => { free = false; return turn(i, !still); };
  back.onclick = () => choose(index - 1); next.onclick = () => choose(index + 1);
  root.ready = turn(index, false, +ask.get('t') || 0);
  // Play only while a tenth of the film box or more is on the screen. On a small phone no more than that may show when the page opens.
  if ('IntersectionObserver' in window) new IntersectionObserver(es => { seen = es[es.length - 1].intersectionRatio >= .1; if (free) film?.run(seen); else if (!seen) film?.run(false); }, {threshold: .1}).observe(panel);
  return root;
};
})();
