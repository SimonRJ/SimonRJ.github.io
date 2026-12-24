// Explained Papers: the problem list beside each paper (read/<id>.html), and a plain note at read/#<id>
// for a problem without one. workspace.js draws the list and asks window.libraryView, defined here,
// where each row leads. The papers get their frame from research/tools/paper_pages.py.
// Data: assets/papers/list.js on a paper, assets/problems.js on read/index.html.
(function () {
  'use strict';
  const PROBLEMS = window.PROBLEMS || [], here = document.body.dataset.problem, onPaper = !!here;
  const bySlug = {};
  PROBLEMS.forEach(p => { bySlug[p.id.toLowerCase()] = p; });
  const reader = p => p.slots.find(s => s.kind === 'explained' && /^read\//.test(s.href || ''));
  const withPaper = PROBLEMS.filter(reader);
  const LEGEND = { answer: 'Explains the answer', proposed: 'Explains a proposed answer', progress: 'Explains progress so far', none: 'No explained paper yet' };
  const kindOf = p => !reader(p) ? 'none' : p.status === 'solved' || p.status === 'disproved' ? 'answer' : p.status === 'pending' ? 'proposed' : 'progress';
  const address = p => reader(p) ? '../' + reader(p).href : '../read/#' + p.id.toLowerCase();

  function el(tag, attrs, kids) {
    const n = document.createElement(tag);
    Object.entries(attrs || {}).forEach(([k, v]) => {
      if (k === 'text') n.textContent = v;
      else if (k === 'onclick') n.onclick = v;
      else if (v !== null && v !== undefined) n.setAttribute(k, v);
    });
    n.append(...(kids || []).filter(Boolean));
    return n;
  }
  const out = (href, text, cls) => el('a', { href, class: cls, text, target: '_blank', rel: 'noopener' });

  // The switch keeps its place while the reader goes from paper to paper.
  const KEY = 'papers-only';
  let only = false, drawn = null;
  try { only = sessionStorage.getItem(KEY) === '1'; } catch (e) { /* private mode */ }

  // ---------- a problem without an explained paper ----------
  const WAITING = {
    open: 'The problem is still open, and no paper about it has been explained here yet.',
    partial: 'The problem is partly solved. The papers on the solved part have not been explained here yet.',
    pending: 'An answer has been put forward. It has not been explained here yet.',
    solved: 'The problem is solved. The solution has not been explained here yet.',
    disproved: 'The problem has been answered. The answer has not been explained here yet.'
  };
  function note(p) {
    const six = p.set === 'six' && p.slots.find(s => s.kind === 'explained' && s.href);
    const f = p.statement.formal, at = PROBLEMS.indexOf(p), source = p.cite.solutions[0];
    const next = PROBLEMS.slice(at + 1).concat(PROBLEMS.slice(0, at)).find(reader);
    const metric = (label, value, cls) => el('div', { class: 'metric' }, [el('span', { class: 'metric-label', text: label }), el('b', { class: 'metric-value ' + (cls || ''), text: value })]);
    const slash = () => el('span', { 'aria-hidden': 'true', text: '/' });
    const box = (id, title, kids) => el('section', { class: 'problem-box', id, 'aria-label': title }, [
      el('div', { class: 'pb-head' }, [el('h2', { text: title })]), el('div', { class: 'pb-body' }, kids)]);
    const question = box('question', 'The question', [el('div', { class: 'formal panel' }, [
      el('div', { class: 'defs' }, (f.definitions || []).map(text => el('p', { text }))), el('div', { class: 'stmt', text: f.statement })])]);
    if (window.renderMathInElement) {
      try {
        window.renderMathInElement(question, { delimiters: [{ left: '$$', right: '$$', display: true }, { left: '$', right: '$', display: false }], throwOnError: false });
      } catch (e) { /* leave the TeX source visible */ }
    }
    return [
      el('div', { class: 'crumbs' }, [el('span', { text: 'Explained papers' }), slash(), el('span', { text: p.topic }), slash(), el('span', { class: 'mono', text: p.id })]),
      el('section', { class: 'hero' }, [
        el('h1', { html: window.titleHtml(p.title) }),
        el('section', { class: 'evidence-line', 'aria-label': 'Status' }, [
          metric('Problem', p.label, 't-' + p.status), metric('Explained paper', 'None yet'), metric(p.history.origin_label || 'First posed', String(p.history.posed_year))])
      ]),
      box('waiting', 'No explained paper yet', [
        el('p', { class: 'pp-lead', text: six ? 'This is one of Simon Watts’s own conjectures. It is still open, so there is no paper to explain yet. You can try it out with real examples.' : WAITING[p.status] || WAITING.open }),
        el('div', { class: 'pp-btns' }, [
          six ? el('a', { class: 'pp-btn', href: '../' + six.href, text: 'Try the conjecture' }) : null,
          el('a', { class: 'pp-btn' + (six ? ' alt' : ''), href: p.page, text: 'Open the problem page' }),
          source ? out(source.url, 'Open the source ↗', 'pp-btn alt') : null,
          el('a', { class: 'pp-btn alt', href: address(next), text: 'Next explained paper · ' + next.id })])]),
      question
    ];
  }

  window.libraryView = {
    section: 'papers',
    page: onPaper,           // the paper is already on the page, so workspace.js draws only the list
    href: address,
    dot: p => 'p-' + kindOf(p),
    note: p => LEGEND[kindOf(p)],
    wanted: p => !only || !!reader(p),
    text: p => { const s = reader(p); return s ? [s.title, s.meta, ...(s.also || []).map(a => a.title)].join(' ') : ''; },
    tools(redraw) {
      const button = (text, value) => el('button', { type: 'button', text, 'aria-pressed': String(only === value), onclick() {
        only = value;
        try { sessionStorage.setItem(KEY, value ? '1' : '0'); } catch (e) { /* private mode */ }
        redraw();
      } });
      return el('div', { class: 'list-tools' }, [
        el('div', { class: 'seg', role: 'group', 'aria-label': 'Which problems to list' }, [button('All ' + PROBLEMS.length, false), button('With a paper ' + withPaper.length, true)]),
        el('ul', { class: 'list-key', 'aria-label': 'What the dots mean' }, Object.keys(LEGEND).map(k => el('li', null, [el('span', { class: 'dot p-' + k }), LEGEND[k]])))
      ]);
    },
    current() {
      if (onPaper) return here;
      const id = location.hash.slice(1).toLowerCase();
      return bySlug[id] ? id : drawn || PROBLEMS.find(p => !reader(p)).id.toLowerCase();
    },
    // The list was opened or closed.
    sidebar(open) {
      if (!onPaper) return;
      window.paperFrame(open);
      // On a phone the list opens at the top, so the explanation at the bottom makes way for it.
      if (open && innerWidth <= 960) document.body.classList.add('sheet-min');
    },
    // Draws the page and says whether the list has to be drawn again.
    render(main, p, footer) {
      const id = p.id.toLowerCase();
      if (onPaper) {
        const again = location.hash === '#list';   // the tab, chosen while its own paper is open
        if (again) { history.replaceState({ list: true }, '', location.pathname + location.search); scrollTo(0, 0); }
        if (drawn && !again) return false;
        document.getElementById('index-toggle')?.remove();
        drawn = id;
        return true;
      }
      if (reader(p)) { location.replace(address(p)); return false; }
      if (id === drawn) return false;
      drawn = id;
      document.title = p.id + ' · Explained Papers · Combinatorics Library';
      const at = PROBLEMS.indexOf(p), n = PROBLEMS.length;
      const side = (x, text) => el('a', { href: address(x) }, [el('span', { text }), x.id]);
      main.replaceChildren(...note(p), el('nav', { class: 'pager', 'aria-label': 'Next and previous problems' }, [side(PROBLEMS[(at + n - 1) % n], '← Previous'), side(PROBLEMS[(at + 1) % n], 'Next →')]), footer);
      document.documentElement.style.visibility = '';   // read/index.html hides itself until the note is there
      return true;
    }
  };
})();
