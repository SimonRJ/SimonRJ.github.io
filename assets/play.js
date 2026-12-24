// The moving pictures on the overview page: five of the films from assets/films, one after another.
// They play in turn until the visitor uses a control. Each film also stands on its own problem's page.
(() => {
'use strict';
const {K: {mod}, FILMS: ALL, player, node} = window.films;
const NAMES = [['clock', 'OPAC-001'], ['signs', 'OPAC-038'], ['folds', 'Other-01'], ['sunflowers', 'Other-13'], ['shadows', 'OPAC-018']].map(([id, source]) => [id, ALL[source.toLowerCase()].name, source]);
window.playground = function () {
  const root = node('section', {class: 'play', 'aria-label': 'Problems and solutions in motion'});
  const head = node('div', {class: 'play-head'}, root);
  const back = node('button', {type: 'button', class: 'play-turn', 'aria-label': 'Previous animation'}, head, '←');
  const middle = node('div', {}, head), title = node('h2', {}, middle), marks = node('div', {class: 'play-dots'}, middle);
  const next = node('button', {type: 'button', class: 'play-turn', 'aria-label': 'Next animation'}, head, '→');
  const deck = node('div', {class: 'play-deck'}, root), still = window.matchMedia?.('(prefers-reduced-motion: reduce)').matches;
  const ask = new URLSearchParams(location.search), wanted = NAMES.findIndex(([id]) => id === ask.get('play')), now = new Date();
  // Films play in turn by themselves only until a visitor uses any control, and never with reduced motion.
  let index = wanted >= 0 ? wanted : Math.floor(Date.UTC(now.getFullYear(), now.getMonth(), now.getDate()) / 864e5) % NAMES.length, free = !still && !ask.get('t'), seen = false, wait = 0;
  const players = [], panels = NAMES.map(([, name, source], i) => {
    const panel = node('div', {class: 'play-panel', role: 'group', 'aria-label': name}, deck);
    players[i] = player(panel, ALL[source.toLowerCase()], {href: '/problems/' + source.toLowerCase() + '.html', source, ended: () => { if (free) wait = setTimeout(() => { if (free && seen) turn((index + 1) % NAMES.length, true); }, 2500); }});
    node('button', {type: 'button', 'aria-label': name + ', ' + (i + 1) + ' of ' + NAMES.length, title: name}, marks).onclick = () => pick(i);
    return panel;
  });
  root.addEventListener('touched', () => { free = false; clearTimeout(wait); });
  function turn(i, start) {
    players[index]?.run(false); clearTimeout(wait); index = mod(i, NAMES.length); title.textContent = NAMES[index][1];
    panels.forEach((panel, k) => panel.classList.toggle('on', k === index));
    [...marks.children].forEach((b, k) => k === index ? b.setAttribute('aria-current', 'true') : b.removeAttribute('aria-current'));
    if (players[index]) { players[index].seek(0); if (start) players[index].run(true); }
  }
  function pick(i) { free = false; turn(i, !still); }
  back.onclick = () => pick(index - 1); next.onclick = () => pick(index + 1);
  turn(index, false); if (ask.get('t')) players[index]?.seek(+ask.get('t'));
  // Play only while the section is on the screen.
  if (free && 'IntersectionObserver' in window) new IntersectionObserver(es => { seen = es[es.length - 1].isIntersecting; if (free) players[index]?.run(seen); else if (!seen) players[index]?.run(false); }, {threshold: .35}).observe(deck);
  return root;
};
})();
