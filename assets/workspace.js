// Home page: problem library with a dossier for each problem.
// Data comes from assets/problems.js (built by research/tools/build_site.py).
(function () {
  'use strict';
  var P = window.PROBLEMS || [];
  var byId = {};
  P.forEach(function (p) { byId[p.id.toLowerCase()] = p; });
  var YEAR = 2026;
  var TABS = [['research', 'Research'], ['overview', 'Overview'], ['status', 'Status and sources'], ['cite', 'Cite']];
  var STATE_LABEL = { available: 'Available', planned: 'Planned', progress: 'In progress', none: 'Not solved yet', announced: 'Announced', proposed: 'Proposed' };
  var SLOT_NAME = { video: 'Explainer video', interactive: 'Interactive explainer', lean: 'Lean proof', paper: 'Solution paper' };
  var CTA = { video: 'Watch', interactive: 'Open the explainer', lean: 'View the proof', paper: 'Read the paper' };
  var ICON = {
    video: '<circle cx="32" cy="32" r="22"/><path d="M27 22v20l16-10z" fill="currentColor"/>',
    interactive: '<rect x="10" y="12" width="44" height="32" rx="4"/><path d="M30 30l14 6-6 2-2 6z" fill="currentColor"/><path d="M24 52h16"/>',
    lean: '<path d="M24 18 10 32l14 14M40 18l14 14-14 14"/><path d="M28 34l4 4 8-12"/>',
    paper: '<rect x="14" y="8" width="36" height="48" rx="3"/><path d="M22 20h20M22 28h20M22 36h14"/>'
  };
  var SOLVED_LABEL = { solved: 'Solved by', disproved: 'Disproved by' };
  var query = '';

  function el(tag, attrs, kids) {
    var n = document.createElement(tag);
    if (attrs) Object.keys(attrs).forEach(function (k) {
      if (k === 'text') n.textContent = attrs[k];
      else if (k === 'html') n.innerHTML = attrs[k];
      else if (attrs[k] !== null && attrs[k] !== undefined && attrs[k] !== false) n.setAttribute(k, attrs[k]);
    });
    (kids || []).forEach(function (c) { if (c) n.appendChild(typeof c === 'string' ? document.createTextNode(c) : c); });
    return n;
  }
  function ext(href) { return /^https?:/.test(href); }
  function link(href, attrs, kids) {
    attrs = attrs || {};
    attrs.href = href;
    if (ext(href)) { attrs.target = '_blank'; attrs.rel = 'noopener'; }
    return el('a', attrs, kids);
  }
  function svg(kind) {
    return el('span', { 'aria-hidden': 'true', html: '<svg viewBox="0 0 64 64" fill="none" stroke="currentColor" stroke-width="2">' + ICON[kind] + '</svg>' });
  }
  function setName(p) { return p.set === 'opac' ? 'OPAC' : 'Stanley'; }

  // ----- sidebar -----
  var tree = document.getElementById('tree');
  var searchBox = document.getElementById('q');
  function renderTree(current) {
    tree.textContent = '';
    var q = query.trim().toLowerCase();
    var shown = 0;
    tree.appendChild(link('#', { class: 'navlink', 'aria-current': current ? null : 'page' }, [el('span', { class: 't', text: 'All problems' })]));
    [['opac', 'OPAC'], ['stanley', 'Stanley']].forEach(function (c) {
      var items = P.filter(function (p) {
        return p.set === c[0] && (!q || (p.id + ' ' + p.title + ' ' + p.topic + ' ' + p.history.posed_by + ' ' + (p.history.solved_by || '')).toLowerCase().indexOf(q) >= 0);
      });
      if (!items.length) return;
      shown += items.length;
      var list = el('div', { class: 'items' });
      items.forEach(function (p) {
        list.appendChild(link('#' + p.id.toLowerCase(), { class: 'navlink', 'aria-current': current === p ? 'page' : null }, [
          el('span', { class: 'dot s-' + p.status }), el('span', { class: 'mono', text: p.num }), el('span', { class: 't', text: p.title })
        ]));
      });
      tree.appendChild(el('div', null, [el('div', { class: 'group-head' }, [el('span', { text: c[1] }), el('span', { class: 'mono', text: String(items.length) })]), list]));
    });
    if (q && !shown) tree.appendChild(el('p', { class: 'nomatch', text: 'No problems match that search.' }));
  }
  searchBox.addEventListener('input', function () { query = searchBox.value; renderTree(currentProblem()); });
  document.addEventListener('keydown', function (e) {
    if (e.key === '/' && document.activeElement !== searchBox && !/input|textarea/i.test(document.activeElement.tagName)) {
      e.preventDefault(); searchBox.focus();
    }
  });

  // ----- views -----
  var main = document.getElementById('main');
  function currentProblem() {
    var h = decodeURIComponent(location.hash.replace(/^#/, '')).split('/');
    return byId[h[0]] || null;
  }
  function historyBlock(p) {
    var h = p.history;
    var openNow = !h.solved_by;
    var span = (openNow ? YEAR : h.solved_year) - h.posed_year;
    var label = SOLVED_LABEL[p.status] || (p.label === 'Announced' ? 'Announced by' : p.label === 'Proposed' ? 'Proof proposed by' : 'Status');
    var yr = el('span', { class: 'yr' }, [String(h.posed_year)]);
    if (!h.checked) yr.appendChild(el('span', { class: 'unsure', text: 'Not yet confirmed' }));
    var box = el('section', { class: 'history', 'aria-label': 'History' }, [
      el('div', { class: 'side' }, [el('span', { class: 'k', text: 'First posed' }), el('span', { class: 'who', text: h.posed_by }), yr]),
      el('div', { class: 'gap' }, [el('b', { text: span <= 0 ? 'Same year' : span + (span === 1 ? ' year' : ' years') }), el('span', { text: openNow ? 'and counting' : 'to answer' })]),
      el('div', { class: 'side' }, [
        el('span', { class: 'k', text: label }),
        el('span', { class: 'who ' + (openNow ? 't-open' : 't-' + p.status), text: openNow ? (p.status === 'partial' ? 'Still open, with partial results' : 'Still open') : h.solved_by }),
        el('span', { class: 'yr', text: openNow ? 'Waiting for a solver' : String(h.solved_year) })
      ])
    ]);
    if (h.note) box.appendChild(el('div', { class: 'note', text: h.note }));
    return box;
  }
  function slotCard(s) {
    var on = !!s.href;
    var body = el('div', { class: 'body' }, [el('span', { class: 'k', text: SLOT_NAME[s.kind] }), el('h3', { text: s.title }), el('p', { text: s.meta })]);
    (s.also || []).forEach(function (a) { body.appendChild(link(a.href, { class: 'also' }, ['Also: ' + a.title])); });
    if (on) body.appendChild(link(s.href, { class: 'go' }, [CTA[s.kind]]));
    return el('article', { class: 'slot ' + (on ? 'on' : 'off') }, [
      el('div', { class: 'art k-' + s.kind }, [svg(s.kind), el('span', { class: 'state', text: STATE_LABEL[s.state] || 'Available' })]),
      body
    ]);
  }
  function copyBtn(textFn, label) {
    var b = el('button', { type: 'button', class: 'copy', text: label });
    b.addEventListener('click', function () {
      var done = function () { b.textContent = 'Copied'; setTimeout(function () { b.textContent = label; }, 1500); };
      if (navigator.clipboard) navigator.clipboard.writeText(textFn()).then(done, function () { b.textContent = 'Select and copy'; });
    });
    return b;
  }
  function citeBlock(c) {
    var head = el('div', { class: 'ref-head' }, [link(c.url, { class: 'ref-link' }, ['Open the source'])]);
    if (!c.checked) head.appendChild(el('span', { class: 'unsure', text: 'Not yet confirmed' }));
    return el('div', { class: 'ref' }, [
      el('p', { class: 'ref-text', text: c.text }),
      head,
      el('div', { class: 'ref-tools' }, [copyBtn(function () { return c.text; }, 'Copy citation'), copyBtn(function () { return c.bibtex; }, 'Copy BibTeX')]),
      el('pre', { text: c.bibtex })
    ]);
  }
  function siteFooter() {
    return el('footer', { class: 'sitefoot' }, [
      el('p', null, [el('b', { text: 'Cite this website: ' }), 'Simon Watts, OPAC and Stanley Problems, https://simonrj.github.io/, ' + YEAR + '.']),
      el('p', { text: 'This site is maintained by one person, with help from AI tools. Names, dates, statuses and references are checked where possible but may contain errors, so check the original papers before you rely on or cite them. Entries marked “Not yet confirmed” could not be traced to a first source.' }),
      el('p', null, ['Spotted a mistake? ', link('https://github.com/SimonRJ/SimonRJ.github.io/issues', null, ['Report it on GitHub']), ' · ', link('problems/register.csv', null, ['Progress register (CSV)']), ' · © ' + YEAR + ' Simon Watts'])
    ]);
  }
  var VIEW_KEY = 'problem-view';
  function savedView() { try { return localStorage.getItem(VIEW_KEY) || 'formal'; } catch (e) { return 'formal'; } }
  function math(node) {
    if (window.renderMathInElement) {
      try {
        window.renderMathInElement(node, { delimiters: [{ left: '$$', right: '$$', display: true }, { left: '$', right: '$', display: false }], throwOnError: false });
      } catch (e) { /* leave the TeX source visible */ }
    }
    return node;
  }
  var timer = null;
  var reduce = window.matchMedia && window.matchMedia('(prefers-reduced-motion: reduce)').matches;
  function stopTimer() { if (timer) { clearInterval(timer); timer = null; } }
  // A ~30 second explainer: the diagram builds up step by step while each step's caption plays.
  function animation(il, finalLabel, finalText) {
    var n = il.steps.length;
    var per = 26 / n, total = 26 + 4;
    var stage = el('div', { class: 'stage', role: 'img', 'aria-label': il.svg_alt, html: il.svg });
    var parts = [].slice.call(stage.querySelectorAll('[data-step]'));
    var cap = el('div', { class: 'cap', 'aria-live': 'polite' });
    var end = el('div', { class: 'big-q' }, [el('span', { text: finalLabel }), finalText]);
    var bar = el('div', { class: 'bar-fill' });
    var playBtn = el('button', { type: 'button', class: 'play-btn' });
    var clock = el('span', { class: 'clock mono' });
    var dots = el('div', { class: 'dots', role: 'group', 'aria-label': 'Jump to a step' });
    var steps = el('ol', { class: 'steps' });
    var t = 0, playing = false;
    il.steps.forEach(function (s, i) {
      var d = el('button', { type: 'button', 'aria-label': 'Step ' + (i + 1) + ': ' + s.title, text: String(i + 1) });
      d.addEventListener('click', function () { pause(); seek(i * per + 0.01); });
      dots.appendChild(d);
      steps.appendChild(el('li', null, [el('b', { text: s.title }), el('span', { text: s.text })]));
    });
    var fin = el('button', { type: 'button', 'aria-label': finalLabel, text: '?' });
    fin.addEventListener('click', function () { pause(); seek(26.01); });
    dots.appendChild(fin);
    var lastScene = -2;
    function scene(time) { return time >= 26 ? n : Math.min(n - 1, Math.floor(time / per)); }
    function draw() {
      var k = scene(t);
      parts.forEach(function (e) {
        var s = parseInt(e.getAttribute('data-step'), 10) || 1;
        var on = s <= k + 1;
        e.classList.toggle('hidden', !on);
        e.classList.toggle('now', on && s === k + 1 && k < n);
      });
      if (k !== lastScene) {
        lastScene = k;
        cap.textContent = '';
        if (k < n) {
          cap.appendChild(el('span', { class: 'cap-n mono', text: 'Step ' + (k + 1) + ' of ' + n }));
          cap.appendChild(el('b', { text: il.steps[k].title }));
          cap.appendChild(el('p', { text: il.steps[k].text }));
          math(cap);
        }
        end.hidden = k < n;
        [].forEach.call(dots.children, function (d, i) { d.setAttribute('aria-current', i === k ? 'step' : 'false'); });
        [].forEach.call(steps.children, function (li, i) { li.classList.toggle('on', i === k); });
      }
      bar.style.width = (100 * Math.min(t, total) / total).toFixed(1) + '%';
      clock.textContent = Math.floor(t) + 's / ' + total + 's';
      playBtn.textContent = playing ? 'Pause' : (t >= total ? 'Replay' : (t > 0 ? 'Play' : 'Play the ' + total + '-second explainer'));
    }
    function seek(x) { t = Math.max(0, Math.min(total, x)); draw(); }
    function pause() { playing = false; stopTimer(); draw(); }
    function play() {
      if (t >= total) t = 0;
      stopTimer(); playing = true;
      timer = setInterval(function () { t += 0.1; if (t >= total) { t = total; pause(); } else draw(); }, 100);
      draw();
    }
    playBtn.addEventListener('click', function () { if (playing) pause(); else play(); });
    if (reduce) t = 0.01;
    draw();
    math(steps); math(end);
    return el('div', { class: 'anim' }, [
      el('div', { class: 'anim-grid' }, [
        el('div', { class: 'screen' }, [stage, cap, end, el('div', { class: 'bar' }, [bar])]),
        steps
      ]),
      el('div', { class: 'controls' }, [playBtn, dots, clock])
    ]);
  }
  function twoWay(title, label, formalNode, illusFn) {
    var box = el('section', { class: 'problem-box', 'aria-label': title });
    var head = el('div', { class: 'pb-head' }, [el('h2', { text: title })]);
    var seg = el('div', { class: 'seg', role: 'group', 'aria-label': label });
    var body = el('div', { class: 'pb-body' });
    var views = [['formal', 'Full statement'], ['illustrated', 'Illustrated']];
    var btns = views.map(function (v) {
      var b = el('button', { type: 'button', text: v[1] });
      b.addEventListener('click', function () { show(v[0]); try { localStorage.setItem(VIEW_KEY, v[0]); } catch (e) {} });
      seg.appendChild(b);
      return b;
    });
    head.appendChild(seg);
    function show(which) {
      stopTimer();
      btns.forEach(function (b, i) { b.setAttribute('aria-pressed', String(views[i][0] === which)); });
      body.textContent = '';
      body.appendChild(which === 'illustrated' ? illusFn() : formalNode());
      math(body);
    }
    show(savedView());
    box.appendChild(head);
    box.appendChild(body);
    return box;
  }
  function formalView(f, url, kicker) {
    var defs = el('div', { class: 'defs' }, (f.definitions || []).map(function (d) { return el('p', { text: d }); }));
    var src = el('p', { class: 'src' }, ['As stated in: ' + f.source + '. ', link(url, null, ['Open the source'])]);
    if (!f.checked) src.appendChild(el('span', { class: 'unsure', text: 'Not yet confirmed' }));
    var kids = [defs, el('div', { class: 'stmt', text: f.statement })];
    if (f.caveat) kids.push(el('p', { class: 'caveat', text: f.caveat }));
    kids.push(src);
    return el('div', { class: 'formal panel' }, kids);
  }
  function statementBlock(p) {
    var st = p.statement;
    return twoWay('The problem', 'How to show the problem',
      function () { return formalView(st.formal, p.cite.original.url); },
      function () { var il = st.illustrated; return el('div', { class: 'illus panel' }, [animation(il, 'The big question', il.question), el('p', { class: 'why', text: il.takeaway })]); });
  }
  function solutionBlock(p) {
    var so = p.statement.solution;
    if (!so) return null;
    var title = p.status === 'disproved' ? 'The answer: disproved' : p.label === 'Announced' ? 'The announced answer' : p.label === 'Proposed' ? 'The proposed answer' : 'The solution';
    var url = p.cite.solutions.length ? p.cite.solutions[0].url : p.page;
    return twoWay(title, 'How to show the solution',
      function () { return formalView(so.formal, url); },
      function () { var il = so.illustrated; return el('div', { class: 'illus panel' }, [animation(il, 'In short', il.answer)]); });
  }
  function renderProblem(p, tab) {
    var idx = P.indexOf(p);
    var same = P.filter(function (x) { return x.set === p.set; });
    var ready = p.slots.filter(function (s) { return s.href; }).length;
    var base = '#' + p.id.toLowerCase();
    document.title = p.id + ' · ' + p.title + ' · OPAC and Stanley Problems';
    var strip = el('div', { class: 'strip', role: 'list', 'aria-label': 'Problems in ' + setName(p) });
    same.forEach(function (x) {
      strip.appendChild(link('#' + x.id.toLowerCase(), { class: 'dot s-' + x.status, role: 'listitem', 'aria-label': x.id + ' · ' + x.label, title: x.id + ' · ' + x.title, 'aria-current': x === p ? 'page' : null }));
    });
    var badges = el('div', { class: 'badges' }, [el('span', { class: 'badge' }, [el('span', { class: 'dot s-' + p.status }), el('span', { class: 't-' + p.status, text: p.label })])]);
    if (p.lean) badges.appendChild(el('span', { class: 'badge dark', text: 'Lean 4 proof' }));
    var tabs = el('nav', { class: 'tabs', 'aria-label': 'Sections' });
    TABS.forEach(function (t) {
      var a = link(base + (t[0] === 'research' ? '' : '/' + t[0]), { class: 'tab', 'aria-current': tab === t[0] ? 'page' : null }, [t[1]]);
      if (t[0] === 'research') a.appendChild(el('small', { text: ready + ' of 4' }));
      tabs.appendChild(a);
    });
    var panel;
    if (tab === 'overview') {
      panel = el('div', { class: 'overview' }, [
        el('p', { class: 'lead', text: p.explain }),
        el('div', { class: 'links' }, [
          link(p.slots[0].href, null, ['Short film', el('span', { 'aria-hidden': 'true', text: '→' })]),
          link(p.slots[1].href, null, ['Worked example', el('span', { 'aria-hidden': 'true', text: '→' })]),
          link(p.page, { class: 'primary' }, ['Full ' + p.id + ' page', el('span', { 'aria-hidden': 'true', text: '→' })])
        ])
      ]);
    } else if (tab === 'status') {
      panel = el('div', { class: 'statusbox' }, [
        el('div', { class: 'big' }, [el('span', { class: 'dot s-' + p.status }), el('span', { class: 't-' + p.status, text: p.label })]),
        el('p', { text: p.explain }),
        el('p', { class: 'small' }, ['First posed in: ' + p.cite.original.text]),
        el('p', { class: 'small' }, ['Checked against the progress register on ' + p.reviewed + '. ', link(p.original, null, ['Read the original question']), ' · ', link(p.page + '#status', null, ['All sources'])])
      ]);
    } else if (tab === 'cite') {
      panel = el('div', { class: 'cite' }, [
        el('h2', { text: 'Original conjecture' }),
        citeBlock(p.cite.original),
        el('h2', { text: p.cite.solutions.length > 1 ? 'Solution papers' : 'Solution paper' })
      ].concat(p.cite.solutions.length ? p.cite.solutions.map(citeBlock) : [el('p', { class: 'small', text: 'No solution yet. This section fills in when someone solves ' + p.id + '.' })]));
    } else {
      panel = el('div', { class: 'slots' }, p.slots.map(slotCard));
    }
    panel.classList.add('panel');
    math(panel);
    var prev = P[(idx + P.length - 1) % P.length], next = P[(idx + 1) % P.length];
    stopTimer();
    main.textContent = '';
    [
      el('div', { class: 'crumbs' }, [link('#', null, ['All problems']), el('span', { 'aria-hidden': 'true', text: '/' }), el('span', { text: setName(p) }), el('span', { 'aria-hidden': 'true', text: '/' }), el('span', { text: p.topic }), el('span', { 'aria-hidden': 'true', text: '/' }), el('span', { class: 'mono', text: p.id })]),
      el('section', { class: 'hero' }, [
        el('span', { class: 'ghost', 'aria-hidden': 'true', text: p.num }),
        badges,
        el('h1', { text: p.title }),
        historyBlock(p),
        el('span', { class: 'strip-label', text: 'Where it sits among the ' + same.length + ' ' + setName(p) + ' problems' }),
        strip
      ]),
      statementBlock(p),
      solutionBlock(p),
      tabs, panel,
      el('nav', { class: 'pager', 'aria-label': 'Next and previous problems' }, [
        link('#' + prev.id.toLowerCase(), null, [el('span', { text: '← Previous' }), prev.id]),
        link('#' + next.id.toLowerCase(), null, [el('span', { text: 'Next →' }), next.id])
      ])
    ].filter(Boolean).forEach(function (n) { main.appendChild(n); });
    main.appendChild(siteFooter());
  }
  function renderHome() {
    document.title = 'OPAC and Stanley Problems';
    stopTimer();
    main.textContent = '';
    main.appendChild(document.getElementById('home-tpl').content.cloneNode(true));
    ['opac', 'stanley'].forEach(function (s) {
      var box = document.getElementById('list-' + s);
      P.filter(function (p) { return p.set === s; }).forEach(function (p) {
        var h = p.history;
        var ans = h.solved_by ? (SOLVED_LABEL[p.status] || p.label) + ' · ' + h.solved_by + ', ' + h.solved_year : 'Still open';
        box.appendChild(link('#' + p.id.toLowerCase(), { class: 'prow' }, [
          el('span', { class: 'mono id', text: p.id }),
          el('span', { class: 'main' }, [el('b', { text: p.title }), el('span', { class: 'sub', text: 'Posed by ' + h.posed_by + ', ' + h.posed_year + ' · ' + ans })]),
          el('span', { class: 'st' }, [el('span', { class: 'dot s-' + p.status }), el('span', { class: 't-' + p.status, text: p.label })])
        ]));
      });
    });
    main.appendChild(siteFooter());
    window.scrollTo(0, 0);
  }
  function route() {
    var parts = decodeURIComponent(location.hash.replace(/^#/, '')).split('/');
    var p = byId[parts[0]];
    if (p) {
      var tab = TABS.some(function (t) { return t[0] === parts[1]; }) ? parts[1] : 'research';
      renderProblem(p, tab);
      window.scrollTo(0, 0);
    } else {
      renderHome();
    }
    renderTree(p || null);
  }
  window.addEventListener('hashchange', route);
  route();
})();
