// Welcome guide: the site's front page. Explains what is on the site, how to
// find your way, what each part of a problem page shows, and what Lean 4 is,
// with a live example of a Lean proof being built.
(function () {
  'use strict';
  var P = window.PROBLEMS || [];
  function el(tag, attrs, kids) {
    var n = document.createElement(tag);
    if (attrs) Object.keys(attrs).forEach(function (k) {
      var v = attrs[k];
      if (v === null || v === undefined || v === false) return;
      if (k === 'text') n.textContent = v;
      else if (k === 'html') n.innerHTML = v;
      else if (k.slice(0, 2) === 'on') n.addEventListener(k.slice(2), v);
      else n.setAttribute(k, v);
    });
    (kids || []).forEach(function (c) { if (c) n.appendChild(typeof c === 'string' ? document.createTextNode(c) : c); });
    return n;
  }
  var reduce = window.matchMedia && window.matchMedia('(prefers-reduced-motion: reduce)').matches;
  var timers = [];
  function later(f, ms) { var t = setTimeout(f, ms); timers.push(t); return t; }
  function clearAll() { timers.forEach(clearTimeout); timers = []; if (window.__wObs) window.__wObs.forEach(function (o) { o.disconnect(); }); window.__wObs = []; }
  function observe(node, f, margin) {
    if (!('IntersectionObserver' in window)) { f(); return; }
    var o = new IntersectionObserver(function (es) { if (es.some(function (e) { return e.isIntersecting; })) { o.disconnect(); f(); } }, { rootMargin: margin || '0px' });
    o.observe(node);
    (window.__wObs = window.__wObs || []).push(o);
  }
  function count(f) { return P.filter(f).length; }
  function slot(p, k) { return (p.slots || []).filter(function (s) { return s.kind === k && s.href; })[0]; }

  // ---------- 1. hero ----------
  function hero() {
    var n = P.length;
    var solved = count(function (p) { return p.status === 'solved' || p.status === 'disproved'; });
    var lean = count(function (p) { return slot(p, 'lean'); });
    var vids = count(function (p) { return p.videos && p.videos.problem; });
    var expl = count(function (p) { return slot(p, 'explained'); });
    return el('section', { class: 'w-hero' }, [
      el('p', { class: 'w-kicker', text: 'Welcome' }),
      el('h1', { html: 'Hard maths,<br>made visible' }),
      el('p', { class: 'w-lead', text: 'This site collects ' + n + ' research problems from algebraic combinatorics and nearby areas. Some were open for decades. For each one you can read the exact question, watch a one-minute animated video, see who asked it and who answered it, and, where it exists, open the solution paper, an explained reading of it, and a proof checked by the computer program Lean.' }),
      el('p', { class: 'w-lead', text: 'The aim is simple: show that even very complicated mathematics can be explained with pictures and plain words, so many more people can see what it is about.' }),
      el('div', { class: 'w-cta' }, [
        el('a', { class: 'w-btn', href: '#problems', text: 'Browse all ' + n + ' problems' }),
        el('a', { class: 'w-btn alt', href: 'lean/', text: 'Watch a Lean proof being built' })
      ]),
      el('div', { class: 'w-stats' }, [
        stat(n, 'problems'), stat(solved, 'solved or disproved'), stat(vids, 'one-minute videos', '+ ' + count(function (p) { return p.videos && p.videos.solution; }) + ' solution videos'), stat(lean, 'Lean proofs'), stat(expl, 'explained papers')
      ])
    ]);
  }
  function stat(v, label, sub) { return el('div', { class: 'w-stat' }, [el('b', { text: String(v) }), el('span', { text: label }), sub ? el('small', { text: sub }) : null]); }

  // ---------- 2. the three sections ----------
  function sections() {
    var sets = [
      ['opac', 'OPAC', 'Open Problems in Algebraic Combinatorics', 'A list of open problems posted on the OPAC blog, each proposed by a working mathematician. They cover partitions, symmetric functions, posets, chip-firing, quivers and more.', 'opac-006'],
      ['stanley', 'Stanley', 'From Richard Stanley’s list', 'Problems from Richard Stanley’s famous list of positivity problems and conjectures in algebraic combinatorics. Several have since been solved, and some turned out to be false.', 'stanley-22'],
      ['other', 'Other problems', 'Added over time', 'More problems: two about Miura-ori, a way of folding paper used in solar panels and maps, and two about how negative a row of numbers in a character table can be.', 'other-01']
    ];
    var g = el('div', { class: 'w-sets' });
    sets.forEach(function (s) {
      var list = P.filter(function (p) { return p.set === s[0]; });
      var done = list.filter(function (p) { return p.status === 'solved' || p.status === 'disproved'; }).length;
      var dots = el('div', { class: 'w-dots', 'aria-hidden': 'true' }, list.map(function (p) { return el('span', { class: 'dot s-' + p.status }); }));
      var ex = P.filter(function (p) { return p.id.toLowerCase() === s[4]; })[0];
      g.appendChild(el('article', { class: 'w-set set-' + s[0] }, [
        el('h3', null, [el('span', { text: s[1] }), el('small', { text: list.length + ' problems' })]),
        el('p', { class: 'w-set-sub', text: s[2] }),
        el('p', { text: s[3] }),
        dots,
        el('p', { class: 'w-set-foot', text: done + ' solved or disproved, ' + (list.length - done) + ' still open or partly solved' }),
        ex ? el('a', { href: '#' + ex.id.toLowerCase(), text: 'Try one: ' + ex.id + ', ' + ex.title + ' →' }) : null
      ]));
    });
    return wrap('sections', 'What is on the site', 'The problems come in three sections. On a computer they are listed down the left side; on a phone, use “Browse all problems”. Each coloured square below is one problem.', [g, legend()]);
  }
  function legend() {
    var items = [['solved', 'Solved'], ['disproved', 'Disproved (shown false)'], ['partial', 'Partly solved'], ['pending', 'Announced or proposed answer'], ['open', 'Still open']];
    return el('div', { class: 'w-legend' }, items.map(function (i) { return el('span', null, [el('span', { class: 'dot s-' + i[0] }), i[1]]); }));
  }
  function wrap(id, title, intro, kids) {
    return el('section', { class: 'w-sec', id: 'w-' + id }, [el('h2', { text: title }), intro ? el('p', { class: 'w-intro', html: intro }) : null].concat(kids));
  }

  // ---------- 3. a guided tour of a problem page ----------
  var SPOTS = [
    ['badges', 'Status', 'Every problem shows whether it is solved, disproved (shown to be false), partly solved, has an announced or proposed answer, or is still open. A dark “Lean 4 proof” badge means a computer has checked the answer.'],
    ['history', 'History', 'Who first asked the question and when, who answered it, and how many years that took.'],
    ['strip', 'Where it sits', 'Each little square is one problem from the same section. Tap any square to jump straight to it.'],
    ['problem', 'The problem', 'The exact question. The switch at the top changes between the full mathematical statement and a one-minute video that explains it with animations.'],
    ['solution', 'The solution', 'For solved problems, the answer, again as a full statement or a video.'],
    ['tabs', 'Research and Cite', 'Research shows the tiles below. Cite gives a ready-made reference, with BibTeX, for the original question and for each solution paper.'],
    ['tiles', 'The tiles', 'Each tile opens something: the Lean proof, the solution paper on its own website, and an explained reading of the paper. A greyed tile marked “Planned” is not ready yet.'],
    ['pager', 'Next and previous', 'Step through the problems one by one.']
  ];
  function mock() {
    var d = el('div', { class: 'wm', 'aria-hidden': 'true' });
    d.innerHTML = '' +
      '<div class="wm-crumbs">All problems / Stanley / Graphs / Stanley-22</div>' +
      '<div class="wm-badges" data-spot="badges"><span class="wm-badge"><i class="dot s-disproved"></i>Disproved</span><span class="wm-badge dark">Lean 4 proof</span></div>' +
      '<div class="wm-title">Are claw-free graphs Schur-positive?</div>' +
      '<div class="wm-history" data-spot="history"><div><small>FIRST POSED</small><b>…</b></div><div class="wm-gap"><b>yrs</b><small>to answer</small></div><div><small>DISPROVED BY</small><b class="t-disproved">…</b></div></div>' +
      '<div class="wm-strip" data-spot="strip">' + new Array(25).join('<i></i>') + '<i class="cur"></i></div>' +
      '<div class="wm-box" data-spot="problem"><div class="wm-boxhead"><b>The problem</b><span class="wm-seg"><span>Full statement</span><span class="on">Video</span></span></div><div class="wm-video"><span>▶</span></div></div>' +
      '<div class="wm-box" data-spot="solution"><div class="wm-boxhead"><b>The answer: disproved</b><span class="wm-seg"><span class="on">Full statement</span><span>Video</span></span></div><div class="wm-lines"><i></i><i></i><i class="short"></i></div></div>' +
      '<div class="wm-tabs" data-spot="tabs"><span class="on">Research</span><span>Cite</span></div>' +
      '<div class="wm-tiles" data-spot="tiles"><div><i class="k-lean"></i><small>LEAN PROOF</small><b>Watch it being built</b></div><div><i class="k-paper"></i><small>SOLUTION PAPER</small><b>Read the paper</b></div><div><i class="k-explained"></i><small>EXPLAINED PAPER</small><b>Read it explained</b></div></div>' +
      '<div class="wm-pager" data-spot="pager"><span>← Previous</span><span>Next →</span></div>';
    return d;
  }
  function tour() {
    var m = mock();
    // fill in real details for Stanley-22 where the data has them
    var p = P.filter(function (x) { return x.id === 'Stanley-22'; })[0];
    if (p) {
      var h = p.history;
      m.querySelector('.wm-history div:first-child b').textContent = h.posed_by;
      m.querySelector('.wm-history div:last-child b').textContent = h.solved_by || '…';
      m.querySelector('.wm-gap b').textContent = (h.solved_year - h.posed_year) + ' yrs';
      m.querySelector('.wm-title').textContent = p.title;
      m.querySelector('.wm-crumbs').textContent = 'All problems / Stanley / ' + p.topic + ' / Stanley-22';
    }
    var cap = el('div', { class: 'wt-cap', 'aria-live': 'polite' }, [el('b'), el('p')]);
    var nums = el('div', { class: 'wt-nums', role: 'tablist', 'aria-label': 'Parts of a problem page' });
    var cur = 0, auto = true;
    function show(i) {
      cur = (i + SPOTS.length) % SPOTS.length;
      m.querySelectorAll('[data-spot]').forEach(function (n) { n.classList.toggle('hot', n.getAttribute('data-spot') === SPOTS[cur][0]); });
      cap.firstChild.textContent = (cur + 1) + '. ' + SPOTS[cur][1];
      cap.lastChild.textContent = SPOTS[cur][2];
      Array.prototype.forEach.call(nums.children, function (b, k) { b.setAttribute('aria-selected', String(k === cur)); });
      var hot = m.querySelector('.hot');
      if (hot && m.scrollHeight > m.clientHeight) m.scrollTop = Math.max(0, hot.offsetTop - 40);
    }
    SPOTS.forEach(function (s, i) {
      nums.appendChild(el('button', { type: 'button', role: 'tab', title: s[1], text: String(i + 1), onclick: function () { auto = false; show(i); } }));
    });
    function tick() { if (!auto) return; show(cur + 1); later(tick, 4200); }
    show(0);
    var box = el('div', { class: 'w-tour' }, [el('div', { class: 'wt-stage' }, [m]), el('div', { class: 'wt-side' }, [el('p', { class: 'w-kicker', text: 'A problem page, part by part' }), cap, nums, el('p', { class: 'wt-hint' }, ['This is a small drawing of a real page. ', el('a', { href: '#stanley-22', text: 'Open the real Stanley-22 page →' })])])]);
    if (!reduce) observe(box, function () { later(tick, 4200); });
    return wrap('tour', 'How to find your way', 'Every problem has its own page, laid out the same way. Watch the highlight move round this drawing of a page, or tap a number.', [box]);
  }

  // ---------- 4. the tiles ----------
  var ICON = {
    lean: '<path d="M24 18 10 32l14 14M40 18l14 14-14 14"/><path d="M28 34l4 4 8-12"/>',
    paper: '<rect x="14" y="8" width="36" height="48" rx="3"/><path d="M22 20h20M22 28h20M22 36h14"/>',
    explained: '<rect x="8" y="8" width="32" height="48" rx="3"/><path d="M15 18h18M15 44h14"/><rect x="12" y="25" width="24" height="12" rx="2" stroke-width="2.5"/><path d="M36 31h6"/><rect x="42" y="22" width="16" height="18" rx="3" fill="currentColor"/>',
    video: '<circle cx="32" cy="32" r="22"/><path d="M27 22v20l16-10z" fill="currentColor"/>'
  };
  function svg(k) { return el('span', { class: 'w-ico k-' + k, html: '<svg viewBox="0 0 64 64" fill="none" stroke="currentColor" stroke-width="2" aria-hidden="true">' + ICON[k] + '</svg>' }); }
  function tiles() {
    var leanEx = P.filter(function (p) { return p.id === 'OPAC-006'; })[0];
    var items = [
      ['video', 'One-minute videos', 'Every problem has an animated video of about a minute, and solved problems have a second one for the answer. Switch to them with the “Video” button in the problem box.', '#stanley-05', 'See one'],
      ['paper', 'Solution paper', 'The paper where the answer was published, opened on its own website (arXiv, Zenodo, a journal or the author’s page), so you always read the real source.', '#opac-002', 'See one'],
      ['explained', 'Explained paper', 'A reading copy of a real research paper. Tap any sentence, formula or proof and a panel explains it in plain words, with interactive pictures.', 'read/stanley-20.html', 'Try one'],
      ['lean', 'Lean proof', 'The proof written in Lean 4 and checked by computer. It opens a code window where the proof is typed out step by step, with an explanation beside every step.', leanEx ? 'lean/#opac-006' : 'lean/', 'Watch one']
    ];
    var g = el('div', { class: 'w-tiles' });
    items.forEach(function (t) {
      g.appendChild(el('article', null, [svg(t[0]), el('h3', { text: t[1] }), el('p', { text: t[2] }), el('a', { href: t[3], text: t[4] + ' →' })]));
    });
    return wrap('tiles', 'What each tile and video shows', null, [g]);
  }

  // ---------- 5. Lean ----------
  function leanSec() {
    var s = wrap('lean', 'What is Lean 4?', null, []);
    s.appendChild(el('div', { class: 'w-two' }, [
      el('div', null, [
        el('p', { html: 'Lean is a computer program that checks mathematical proofs. A person writes the definitions, the claim and the proof in Lean’s precise language. Lean then checks <b>every single step</b> against the rules of logic, and refuses anything that does not follow.' }),
        el('p', { html: 'For thousands of years, proofs were checked only by people reading them carefully. Long proofs can hide mistakes that nobody spots for years. With Lean, a computer re-checks the whole argument, so a reader only has to trust a small checking program and a few standard axioms, and make sure the statement says what it should.' }),
        el('p', { html: 'Lean was started by Leonardo de Moura at Microsoft Research. Lean 4 is the current version, and mathematicians around the world have built <b>Mathlib</b>, a shared library of checked mathematics that most of the proofs on this site use.' })
      ]),
      el('div', { class: 'w-kinds' }, [
        el('p', { class: 'w-kicker', text: 'Lean on this site' }),
        el('p', { id: 'w-leancount', text: 'Solved problems on this site have a Lean proof where one has been written. There are three kinds:' }),
        el('ul', null, [
          el('li', { html: '<span class="lp-status full">✓ Fully checked by Lean</span> every step is checked and nothing is assumed beyond Lean’s three standard axioms.' }),
          el('li', { html: '<span class="lp-status conditional">Proved from stated hypotheses</span> every step is checked, but some inputs are assumed. The page says which.' }),
          el('li', { html: '<span class="lp-status progress">Work in progress</span> a checkpoint that still rests on unproved hypotheses.' })
        ])
      ])
    ]));
    s.appendChild(anatomy());
    s.appendChild(walk());
    s.appendChild(live());
    return s;
  }
  // A real theorem, labelled part by part
  function anatomy() {
    var box = el('div', { class: 'w-anat' }, [el('h3', { text: 'How to read a Lean theorem' }), el('p', { class: 'w-intro', html: 'This is a real theorem from the Stanley-22 Lean proof, copied exactly from the file <code>Stanley22.lean</code>. It says a certain graph is a counterexample when there are four variables (another file then extends this to any number). Tap a label to see what that part means.' })]);
    var code = el('div', { class: 'w-anat-code' }, [el('p', { class: 'w-loading', text: 'Loading the Lean file…' })]);
    var note = el('div', { class: 'w-anat-note', 'aria-live': 'polite' });
    box.appendChild(el('div', { class: 'w-anat-grid' }, [code, note]));
    var PARTS = [
      { m: /^theorem counterexample/, label: 'Name', text: '<code>theorem</code> starts a result, and <code>counterexample</code> is its name. Other files can use it by this name.' },
      { m: /∃ \(vs/, label: 'The claim', text: 'Everything after the first colon and before <code>:=</code> is what is claimed. Here: there exist 12 different vertices and a way of joining them (<code>A</code>) so the graph is simple and claw-free, but not Schur positive (<code>¬ Positive</code>).' },
      { m: /:= by$/, label: 'Proof starts', text: '<code>:= by</code> means “and here is the proof, as a list of steps”. Each line below is one step (a tactic).' },
      { m: /^\s*refine/, label: 'Step 1', text: '<code>refine</code> names the graph and fills in the easy facts that were proved earlier. One hole <code>?_</code> is left: show it is not positive.' },
      { m: /^\s*intro h/, label: 'Step 2', text: '“Not positive” means “positive leads to a contradiction”. <code>intro h</code> assumes it is positive and calls that assumption <code>h</code>. Now the goal is <code>False</code>.' },
      { m: /^\s*have/, label: 'Step 3', text: '<code>have</code> proves a fact on the way: if it were positive, a certain coefficient would be at least 0.' },
      { m: /^\s*rw/, label: 'Step 4', text: '<code>rw</code> rewrites using an earlier calculation: that coefficient is exactly −64. So the fact now says 0 ≤ −64.' },
      { m: /^\s*exact/, label: 'Step 5', text: '0 ≤ −64 is false, which <code>decide</code> checks. That is the contradiction, so the proof is complete and Lean accepts it.' }
    ];
    function pick(i, btns) {
      btns.forEach(function (b, k) { b.classList.toggle('on', k === i); });
      code.querySelectorAll('.w-al').forEach(function (r) { r.classList.toggle('on', +r.getAttribute('data-p') === i); });
      note.innerHTML = '<b>' + PARTS[i].label + '</b><p>' + PARTS[i].text + '</p>';
    }
    observe(box, function () {
      fetch('lean/src/stanley-22/Stanley22.lean').then(function (r) { return r.text(); }).then(function (t) {
        var lines = t.split('\n');
        var a = lines.findIndex(function (l) { return /^theorem counterexample/.test(l); });
        if (a < 0) { code.textContent = ''; return; }
        var b = a; while (b + 1 < lines.length && /^\s+\S/.test(lines[b + 1])) b++;
        code.textContent = '';
        var btns = [];
        for (var i = a; i <= b; i++) {
          var pi = -1;
          PARTS.forEach(function (p, k) { if (pi < 0 && p.m.test(lines[i]) && !btns[k]) pi = k; });
          var row = el('div', { class: 'w-al', 'data-p': String(pi) });
          var slotEl = el('span', { class: 'w-tagslot' });
          if (pi >= 0) {
            var b2 = el('button', { type: 'button', class: 'w-tag', text: PARTS[pi].label });
            (function (k) { b2.addEventListener('click', function () { pick(k, btns.filter(Boolean)); }); })(pi);
            btns[pi] = b2;
            slotEl.appendChild(b2);
          }
          row.appendChild(slotEl);
          row.appendChild(el('span', { class: 'w-ln', text: String(i + 1) }));
          row.appendChild(el('code', { text: lines[i] }));
          code.appendChild(row);
        }
        // rows that continue the claim belong to it
        var last = -1;
        code.querySelectorAll('.w-al').forEach(function (r) { var p = +r.getAttribute('data-p'); if (p >= 0) last = p; else if (last === 1) r.setAttribute('data-p', '1'); });
        pick(0, btns.filter(Boolean));
      }).catch(function () { code.textContent = ''; });
    }, '300px');
    return box;
  }
  // An animated walk-through of opening a Lean proof
  var SCENES = [
    ['Open a problem', 'Pick any problem with a dark “Lean 4 proof” badge, such as Stanley-22.'],
    ['Tap the Lean proof tile', 'On the Research tab, the Lean proof tile says “Watch it being built”.'],
    ['Choose a file', 'The file marked ★ holds the main theorem. You can open any other file too.'],
    ['Press Play', 'The real code is typed out one step at a time, highlighted in the window.'],
    ['Read what is happening', 'Beside each step: what it means in plain words and, where recorded, what Lean still has to prove (the line starting ⊢).'],
    ['Check it yourself', 'Download the files and run Lean on your own computer. The page gives every command.']
  ];
  function walk() {
    var phone = el('div', { class: 'ww-phone', 'aria-hidden': 'true' });
    phone.innerHTML = '' +
      '<div class="ww-scr" data-s="0"><div class="ww-h">All problems</div><div class="ww-row"><b>Stanley-21</b><i class="dot s-solved"></i></div><div class="ww-row ww-tap"><b>Stanley-22</b><span class="ww-pill">Lean 4 proof</span><i class="dot s-disproved"></i></div><div class="ww-row"><b>Stanley-23</b><i class="dot s-solved"></i></div><div class="ww-row"><b>Stanley-24</b><span class="ww-pill">Lean 4 proof</span><i class="dot s-solved"></i></div></div>' +
      '<div class="ww-scr" data-s="1"><div class="ww-h">Research · Cite</div><div class="ww-tile ww-tap"><i class="k-lean"></i><small>LEAN PROOF</small><b>Watch it being built</b></div><div class="ww-tile"><i class="k-paper"></i><small>SOLUTION PAPER</small><b>Read the paper</b></div></div>' +
      '<div class="ww-scr" data-s="2"><div class="ww-h">Files</div><div class="ww-file">README.md</div><div class="ww-file">Colourings.lean</div><div class="ww-file">Schur.lean</div><div class="ww-file ww-tap">★ Stanley22.lean</div><div class="ww-file">Totals.lean</div></div>' +
      '<div class="ww-scr dark" data-s="3"><div class="ww-bar"><span class="ww-play ww-tap">▶ Play</span><small>Step 10 of 16</small></div><pre class="ww-code"></pre></div>' +
      '<div class="ww-scr" data-s="4"><div class="ww-h">What’s happening</div><p class="ww-ex">“Not positive” means “positive leads to a contradiction”, so assume it is positive and call that h.</p><div class="ww-goal"><small>AFTER THIS STEP</small><pre></pre></div></div>' +
      '<div class="ww-scr" data-s="5"><div class="ww-h">Check it yourself</div><div class="ww-dl ww-tap">Download stanley-22.zip</div><pre class="ww-term">lake build\nBuild completed successfully.</pre></div>' +
      '<span class="ww-finger"></span>';
    var cap = el('div', { class: 'ww-cap', 'aria-live': 'polite' }, [el('b'), el('p')]);
    var dots = el('div', { class: 'ww-dots' }, SCENES.map(function (s, i) { return el('button', { type: 'button', 'aria-label': 'Step ' + (i + 1) + ': ' + s[0], onclick: function () { auto = false; show(i); } }); }));
    var cur = 0, auto = true;
    // real lines of Stanley22.lean and Lean's recorded goal, filled in once loaded
    var codeLines = ['theorem counterexample :', '  …', '  intro h'], goal = 'h : Positive (alternated line vertices)\n⊢ False';
    function show(i) {
      cur = (i + SCENES.length) % SCENES.length;
      phone.querySelectorAll('.ww-scr').forEach(function (n) { n.classList.toggle('on', +n.getAttribute('data-s') === cur); });
      cap.firstChild.textContent = (cur + 1) + '. ' + SCENES[cur][0];
      cap.lastChild.textContent = SCENES[cur][1];
      Array.prototype.forEach.call(dots.children, function (b, k) { b.setAttribute('aria-current', String(k === cur)); });
      var tap = phone.querySelector('.ww-scr.on .ww-tap');
      var f = phone.querySelector('.ww-finger');
      f.classList.remove('press');
      if (tap) { f.style.left = (tap.offsetLeft + tap.offsetWidth * 0.7) + 'px'; f.style.top = (tap.offsetTop + tap.offsetHeight * 0.6) + 'px'; f.style.opacity = 1; later(function () { f.classList.add('press'); }, 900); }
      else f.style.opacity = 0;
      if (cur === 3) typeCode();
      if (cur === 4) phone.querySelector('.ww-goal pre').textContent = goal;
    }
    function typeCode() {
      var pre = phone.querySelector('.ww-code'), text = codeLines.join('\n'), k = 0;
      pre.textContent = '';
      (function t() { if (cur !== 3) return; k += 2; pre.textContent = text.slice(0, k); if (k < text.length) later(t, 30); })();
    }
    function tick() { if (!auto) return; show(cur + 1); later(tick, 3600); }
    var box = el('div', { class: 'w-walk' }, [phone, el('div', { class: 'ww-side' }, [el('h3', { text: 'How to open a Lean proof' }), cap, dots, el('a', { class: 'w-btn', href: 'lean/#stanley-22', text: 'Try it for real' })])]);
    observe(box, function () {
      fetch('lean/src/stanley-22/Stanley22.lean').then(function (r) { return r.text(); }).then(function (t) {
        var l = t.split('\n'), a = l.findIndex(function (x) { return /^theorem counterexample/.test(x); });
        if (a >= 0) codeLines = l.slice(a, a + 5);
      }).catch(function () {});
      fetch('assets/lean/goals/stanley-22.json').then(function (r) { return r.json(); }).then(function (g) {
        var e = (g.files['Stanley22.lean'] || []).filter(function (x) { return x.tactic === 'intro'; })[0];
        if (e && e.after[0]) goal = e.after[0];
      }).catch(function () {});
      show(0);
      if (!reduce) later(tick, 3600);
    }, '200px');
    return box;
  }
  // The real viewer, playing the real Stanley-22 proof with Lean's recorded goals
  function live() {
    var host = el('div', { class: 'w-live-host' }, [el('p', { class: 'w-loading', text: 'The live example loads when you scroll here.' })]);
    var box = el('div', { class: 'w-live' }, [
      el('h3', { text: 'A real example: watch it now' }),
      el('p', { class: 'w-intro', html: 'This is the actual viewer, playing the real Stanley-22 file. The goals on the right were recorded from a real run of Lean on this file. Press <b>Play</b>, or tap <b>›</b> to go one step at a time.' }),
      host,
      el('p', { class: 'w-more' }, [el('a', { href: 'lean/', text: 'See all ' + count(function (p) { return slot(p, 'lean'); }) + ' Lean proofs →' })])
    ]);
    observe(box, function () { loadViewer(host); }, '400px');
    return box;
  }
  function loadScript(src) { return new Promise(function (res, rej) { var s = document.createElement('script'); s.src = src; s.onload = res; s.onerror = rej; document.head.appendChild(s); }); }
  function loadViewer(host) {
    if (!document.querySelector('link[href^="assets/lean/viewer.css"]')) document.head.appendChild(el('link', { rel: 'stylesheet', href: 'assets/lean/viewer.css?v=20261220d' }));
    var v = '?v=20261220d';
    var chain = window.LeanViewer ? Promise.resolve() : loadScript('assets/lean/catalog.js' + v).then(function () { return loadScript('assets/lean/guide.js' + v); }).then(function () { return loadScript('assets/lean/viewer.js' + v); });
    chain.then(function () {
      var proj = (window.LEAN_CATALOG || []).filter(function (p) { return p.slug === 'stanley-22'; })[0];
      if (!proj) return;
      updateCounts();
      host.textContent = '';
      var viewer = new window.LeanViewer.Viewer(host, { root: 'lean/', assets: 'assets/lean/', embed: true });
      viewer.open(proj, 'Stanley22.lean', 'counterexample');
    }).catch(function () { host.textContent = 'The live example could not load. Open it on the Lean page instead.'; });
  }
  function updateCounts() {
    var c = window.LEAN_CATALOG || [], n = { full: 0, conditional: 0, progress: 0, external: 0 };
    c.forEach(function (p) { n[p.status]++; });
    var t = document.getElementById('w-leancount');
    if (t) t.textContent = c.length + ' problems have a Lean proof: ' + n.full + ' fully checked, ' + n.conditional + ' proved from stated hypotheses, ' + n.progress + ' work in progress' + (n.external ? ', and ' + n.external + ' kept in another mathematician’s project' : '') + '. The three kinds:';
  }

  // ---------- 6. closing ----------
  function closing() {
    var s22 = P.filter(function (p) { return p.id === 'Stanley-22'; })[0];
    var yrs = s22 && s22.history.solved_year ? (s22.history.solved_year - s22.history.posed_year) + '-year-old question' : 'long-standing question';
    return wrap('start', 'Where to start', null, [el('div', { class: 'w-starts' }, [
      start('#stanley-22', 'A surprise answer', 'Stanley-22: a 12-vertex graph that answers a ' + yrs + ' with a surprise, and a Lean proof you can watch.'),
      start('#opac-006', 'A game with chips', 'OPAC-006: fire chips on a number line and they always end up sorted.'),
      start('#other-01', 'Folding paper', 'Other-01: how many flips can it take to turn one Miura-ori fold into another?'),
      start('#problems', 'Everything', 'The full list of all ' + P.length + ' problems.')
    ])]);
  }
  function start(href, t, d) { return el('a', { class: 'w-start', href: href }, [el('b', { text: t }), el('span', { text: d })]); }

  window.renderWelcome = function (main, footer) {
    clearAll();
    document.title = 'OPAC and Stanley Problems · hard maths, made visible';
    main.textContent = '';
    var w = el('div', { class: 'welcome' }, [hero(), sections(), tour(), tiles(), leanSec(), closing()]);
    main.appendChild(w);
    if (footer) main.appendChild(footer);
    if (!/^#w-/.test(location.hash)) window.scrollTo(0, 0);
  };
  window.leaveWelcome = clearAll;
})();
