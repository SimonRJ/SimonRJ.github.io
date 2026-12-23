// The Lean page (lean/index.html): pick a project, pick a file, watch it
// being built, and learn how to check it yourself.
(function () {
  'use strict';
  var CAT = window.LEAN_CATALOG || [];
  var GL = window.LEAN_GLOSSARY || {};
  var TOURS = window.LEAN_TOURS || {};
  var LV = window.LeanViewer, el = LV.el, esc = LV.esc;
  var bySlug = {};
  CAT.forEach(function (p) { bySlug[p.slug] = p; });
  var main = document.getElementById('lp-main');
  var STATUS = {
    full: ['Fully checked by Lean', 'Lean has checked every step. The project contains no <code>sorry</code>, and its axiom check is meant to list only Lean’s three standard axioms.'],
    conditional: ['Proved from stated hypotheses', 'Lean checks every step, but the main theorem assumes some results that are stated, not proved, in this project. Read those assumptions: the theorem is only as good as they are.'],
    progress: ['Work in progress', 'Lean proves the answer <b>only if</b> some big hypotheses are true, and those are not proved yet. This is a checkpoint, not a finished proof.'],
    external: ['Someone else’s project', 'This Lean proof belongs to another project, so its files are not copied here. Open it at its own home.']
  };
  var viewer, current, files;

  function statusBadge(st) { return el('span', { class: 'lp-status ' + st, text: (st === 'full' ? '✓ ' : st === 'external' ? '↗ ' : '') + STATUS[st][0] }); }
  function ghLink(href, text, cls) { return el('a', { href: href, target: '_blank', rel: 'noopener', class: cls || null, text: text }); }

  // ---------- the list of projects ----------
  function grid() {
    var g = el('div', { class: 'lp-grid' });
    CAT.forEach(function (p) {
      var t = TOURS[p.slug] || {};
      g.appendChild(el('a', { class: 'lp-tile', href: '#' + p.slug }, [
        el('span', { class: 'mono id', text: p.id }),
        el('b', { text: p.title }),
        el('span', { class: 'lp-tile-lead', html: t.lead || '' }),
        el('span', { class: 'lp-tile-foot' }, [statusBadge(p.status), el('small', { text: p.status === 'external' ? 'External' : LV.plural(p.fileCount, 'file') + ' · ' + p.lineCount.toLocaleString('en-AU') + ' lines' })])
      ]));
    });
    return g;
  }

  // ---------- one project ----------
  function card(p) {
    var t = TOURS[p.slug] || {};
    var facts = el('div', { class: 'facts' }, [
      el('span', null, [el('b', { text: LV.plural(p.fileCount, 'Lean file') })]),
      el('span', null, [el('b', { text: p.lineCount.toLocaleString('en-AU') }), ' lines']),
      el('span', null, [el('b', { text: p.scan.theorems.toLocaleString('en-AU') }), ' theorems and lemmas']),
      p.toolchain ? el('span', null, ['Lean ', el('b', { text: p.toolchain.replace(/.*:v?/, '') })]) : null,
      p.mathlib ? el('span', null, ['Mathlib ', el('b', { text: p.mathlib })]) : null
    ]);
    var left = el('div', null, [
      el('div', null, [statusBadge(p.status)]),
      el('h2', { text: p.id + ': ' + p.title }),
      el('p', { class: 'lead', html: t.lead || '' }),
      el('p', { class: 'lp-statusnote', html: STATUS[p.status][1] + (p.dependsOn ? ' Its main proof lives in the ' + esc(p.dependsOn) + ' project, which it imports.' : '') + flagNote(p) }),
      facts
    ]);
    if (p.mains && p.mains.length && p.status !== 'external') {
      var m = el('div', { class: 'lp-mains' }, [el('span', { text: 'Main results:' })]);
      if (t.start) m.appendChild(el('button', { type: 'button', class: 'lp-chip star', title: 'The theorem the tour starts at, in ' + p.headline, text: '★ ' + t.start, onclick: function () { openFile(p.headline, t.start, true); } }));
      p.mains.filter(function (x) { return x.name.split('.').pop() !== t.start; }).slice(0, 7).forEach(function (x) {
        if (!x.file) return;
        m.appendChild(el('button', { type: 'button', class: 'lp-chip', title: x.file + ', line ' + x.line, text: x.name.split('.').pop(), onclick: function () { openFile(x.file, x.line - 1, true); } }));
      });
      left.appendChild(m);
    }
    var side = el('div', { class: 'lp-side' }, [
      el('a', { href: '../#' + p.slug, text: '← Back to ' + p.id }),
      ghLink(p.repoUrl, 'Open on GitHub ↗'),
      p.status !== 'external' ? el('a', { href: '#check', text: 'Check it yourself ↓' }) : null
    ]);
    return el('section', { class: 'lp-card' }, [left, side]);
  }
  function flagNote(p) {
    if (!p.flagged || !p.flagged.length) return p.status === 'external' ? '' : ' A scan of the files on this page found no <code>sorry</code>, <code>admit</code> or new <code>axiom</code>.';
    return ' A scan of the files found ' + p.flagged.map(function (f) { return Object.keys(f).filter(function (k) { return k !== 'path'; }).map(function (k) { return f[k] + ' ' + k; }).join(', ') + ' in <code>' + esc(f.path) + '</code>'; }).join('; ') + '.' +
      (p.slug === 'opac-016' ? ' That file is the planned next step, kept outside the build on purpose.' : '');
  }
  function fileList(p, list) {
    var box = el('nav', { class: 'lp-files', 'aria-label': 'Files in ' + p.id });
    var toggle = el('button', { type: 'button', class: 'lp-files-toggle', 'aria-expanded': 'false', onclick: function () { var c = box.classList.toggle('closed'); toggle.setAttribute('aria-expanded', String(!c)); } }, [el('span', { text: 'Choose a file (' + (list.length) + ')' }), el('span', { 'aria-hidden': 'true', text: '▾' })]);
    var filter = el('input', { type: 'search', placeholder: 'Filter files', 'aria-label': 'Filter files' });
    var holder = el('div', { class: 'lp-filelist' });
    box.appendChild(toggle);
    box.appendChild(el('h3', { text: 'Files' }));
    if (list.length > 12) box.appendChild(filter);
    box.appendChild(holder);
    if (window.matchMedia('(max-width:900px)').matches) box.classList.add('closed');
    function draw() {
      holder.textContent = '';
      var q = filter.value.toLowerCase();
      var lastDir = null, shown = 0;
      list.forEach(function (f) {
        if (q && f.path.toLowerCase().indexOf(q) < 0) return;
        if (shown > 400) return;
        shown++;
        var dir = f.path.indexOf('/') >= 0 ? f.path.slice(0, f.path.lastIndexOf('/') + 1) : '';
        if (dir !== lastDir) { if (dir) holder.appendChild(el('div', { class: 'lp-folder', text: dir })); lastDir = dir; }
        var star = f.path === p.headline;
        var b = el('button', { type: 'button', class: 'lp-file', 'data-path': f.path, title: f.path, onclick: function () { openFile(f.path, null, true); if (window.matchMedia('(max-width:900px)').matches) box.classList.add('closed'); } }, [
          el('span', null, [star ? el('span', { class: 'star', title: 'Start here', text: '★ ' }) : null, f.path.split('/').pop()]),
          el('small', { text: f.readme ? 'notes' : f.lines + ' lines' })
        ]);
        holder.appendChild(b);
      });
      if (shown > 400) holder.appendChild(el('p', { class: 'small', text: 'Type in the filter box to find more files.' }));
      markCurrent();
    }
    filter.addEventListener('input', draw);
    draw();
    return box;
  }
  function markCurrent() {
    document.querySelectorAll('.lp-file').forEach(function (b) { b.setAttribute('aria-current', String(viewer && b.getAttribute('data-path') === viewer.path)); });
  }
  function openFile(path, line, scroll) {
    if (!current) return;
    var h = '#' + current.slug + '/' + path;
    if (location.hash !== h) history.replaceState(null, '', h);
    viewer.open(current, path, line).then(markCurrent);
    markCurrent();
    if (scroll) document.getElementById('lp-viewer').scrollIntoView({ behavior: 'smooth', block: 'start' });
  }

  // ---------- how to check it yourself ----------
  function pre(text) {
    var p = el('pre', { text: text });
    var b = el('button', { type: 'button', class: 'lp-copy', text: 'Copy', onclick: function () { if (navigator.clipboard) navigator.clipboard.writeText(text).then(function () { b.textContent = 'Copied'; setTimeout(function () { b.textContent = 'Copy'; }, 1500); }); } });
    return el('div', null, [b, p]);
  }
  function step(title, kids) { return el('li', null, [el('h3', { text: title })].concat(kids)); }
  function para(html) { return el('p', { html: html }); }
  function checkSection(p) {
    var s = el('section', { class: 'lp-sec', id: 'check' });
    s.appendChild(el('h2', { text: 'Check it yourself' }));
    if (p.status === 'external') {
      s.appendChild(para('This proof lives in its own repository, which explains how to build it. ' + 'This page links to the exact version the site refers to.'));
      s.appendChild(el('div', { class: 'btns' }, [ghLink(p.browse, 'This exact version on GitHub', 'lp-btn'), ghLink(p.archive, 'Download it as a zip from GitHub', 'lp-btn alt')]));
      return s;
    }
    var ver = p.toolchain.replace(/.*:v?/, '');
    var dir = p.slug;
    var chk = p.check || 'AxiomCheck.lean';
    var tour = TOURS[p.slug] || {};
    s.appendChild(para('You do not have to trust this website. Lean can check the proof on your own computer in a few commands. The proof is right if the build succeeds, the axiom check lists only <code>propext</code>, <code>Classical.choice</code> and <code>Quot.sound</code>, and the theorem’s statement says what you expect.'));
    var ol = el('ol', { class: 'lp-steps' });
    var dl = [ el('a', { class: 'lp-btn', href: p.zip, download: '' }, ['Download ' + p.zip.split('/').pop() + ' (' + LV.kb(p.zipBytes) + ')']), ghLink(p.browse, 'This exact version on GitHub (' + p.commit.slice(0, 7) + ')', 'lp-btn alt') ];
    var getKids = [para('The zip holds the Lean files and build files exactly as they are at commit <code>' + p.commit.slice(0, 12) + '</code>. Unzip it and open a terminal in the <code>' + dir + '</code> folder.'), el('div', { class: 'btns' }, dl)];
    if (p.repo && !p.local) {
      getKids.push(para('Or copy the repository with git and switch to the same version:'));
      getKids.push(pre('git clone https://github.com/' + p.repo + '\ncd ' + p.repo.split('/')[1] + (p.root ? '/' + p.root : '') + '\ngit checkout ' + p.commit));
    }
    ol.appendChild(step('Get the files', getKids));
    ol.appendChild(step('Install Lean', [
      para('Lean is installed with <b>elan</b>, which reads the file <code>lean-toolchain</code> and fetches exactly the right version, here Lean ' + esc(ver) + '. On macOS or Linux:'),
      pre('curl https://elan.lean-lang.org/elan-init.sh -sSf | sh'),
      para('On Windows, in PowerShell:'),
      pre('curl -O --location https://elan.lean-lang.org/elan-init.ps1\npowershell -ExecutionPolicy Bypass -f elan-init.ps1\ndel elan-init.ps1'),
      para('Prefer an editor? Install <a href="https://code.visualstudio.com/" target="_blank" rel="noopener">VS Code</a> and its <b>Lean 4</b> extension, which sets up elan for you. These commands come from the <a href="https://lean-lang.org/install/manual" target="_blank" rel="noopener">Lean website’s install page</a>.')
    ]));
    var build = [];
    if (p.usesMathlib) build.push(para('This project uses Mathlib. Download a ready-made copy first, or the build will take hours:'), pre('lake exe cache get'));
    build.push(para('Then build everything. Lean checks every proof as it goes:'), pre('lake build'));
    build.push(para('It should finish with <code>Build completed successfully</code>. Any missing step would be reported as an error or as a warning that a declaration uses <code>sorry</code>.'));
    ol.appendChild(step('Build it', build));
    var mains = (p.mains || []).slice(0, 3).map(function (m) { return '\'' + m.name + '\' depends on axioms: [propext, Classical.choice, Quot.sound]'; }).join('\n');
    ol.appendChild(step('Ask which axioms it uses', [
      para('The file <code>' + esc(chk) + '</code> contains <code>#print axioms</code> lines. Run it:'),
      pre(p.checkCmd || ('lake env lean ' + chk)),
      tour.realAxioms ? para('When we ran it, Lean answered like this for the four final results:') : para('For each result, Lean should name only the standard axioms, something like this (Lean writes each name in full, and some results use fewer of the three, or none):'),
      pre(tour.realAxioms || mains || '\'…\' depends on axioms: [propext, Classical.choice, Quot.sound]'),
      para('If you saw <code>sorryAx</code>, a step would be missing. Any other name would be an extra assumption.')
    ]));
    var stmt = [para('The axiom check cannot tell whether the theorem says what you hoped. Open the main file (★ in the file list above) and read the statement: everything in brackets before the colon is assumed.')];
    if (p.status === 'conditional') stmt.push(para('<b>Here this matters.</b> The main theorems take <code>GuptaInputs</code> and <code>TransferTables</code> as assumptions. They are stated in <code>Other02/Main.lean</code> but not proved, so the result holds if those inputs are correct.'));
    if (p.status === 'progress') stmt.push(para('<b>Here this matters.</b> The final theorem takes four big hypotheses that are not proved yet, so this is a checkpoint, not a proof of the answer.'));
    stmt.push(para('To look for missing steps yourself:'), pre('grep -rn "sorry" --include=*.lean .'));
    ol.appendChild(step('Read what is claimed', stmt));
    var more = [
      para('<b>Check again with a second checker.</b> ' + (newChecker(ver) ? 'Lean ' + esc(ver) + ' comes with <code>leanchecker</code>, which replays every proof through Lean’s small trusted kernel once more:' : 'For this version of Lean, the separate tool <a href="https://github.com/leanprover/lean4checker" target="_blank" rel="noopener">lean4checker</a> replays every proof through Lean’s kernel once more (use the release that matches Lean ' + esc(ver) + ').')),
      newChecker(ver) ? pre('lake env leanchecker') : null,
      para('Independent checkers written by other people, such as <a href="https://github.com/ammkrn/nanoda_lib" target="_blank" rel="noopener">nanoda</a> and <a href="https://arxiv.org/abs/2403.14064" target="_blank" rel="noopener">Lean4Lean</a>, can re-check an exported proof with completely separate code.'),
      para('<b>Try Lean in your browser.</b> The <a href="https://live.lean-lang.org/" target="_blank" rel="noopener">Lean 4 web editor</a> runs Lean with Mathlib, so you can paste a short piece and see the goals. It uses its own version of Mathlib and one file at a time, so it is for exploring, not for checking a whole project.'),
      para('<b>Use GitHub in the browser.</b> On the repository page, Code → Codespaces opens a computer in the cloud where you can run the commands above without installing anything (free hours are limited).')
    ];
    if (p.slug === 'stanley-22') more.unshift(para('<b>We did this ourselves.</b> For this page we rebuilt Stanley-22 with Lean 4.19.0. The build succeeded, and for all 18 results in <code>Build.lean</code> Lean reported only standard axioms (some use just <code>propext</code>, and one uses none). The goals shown in the viewer were recorded during that run.'));
    ol.appendChild(step('Other ways to check', more.filter(Boolean)));
    s.appendChild(ol);
    return s;
  }
  function newChecker(ver) { var m = /^(\d+)\.(\d+)/.exec(ver); return m && (+m[1] > 4 || (+m[1] === 4 && +m[2] >= 28)); }

  // ---------- learn: Lean in a minute ----------
  function learnSection() {
    var s = el('section', { class: 'lp-sec', id: 'learn' });
    s.appendChild(el('h2', { text: 'Lean in a minute' }));
    s.appendChild(para('Lean is a computer program that checks mathematical proofs. You write the definitions, the statement and the proof in a precise language, and Lean refuses to accept anything that does not follow, step by step, from the rules of logic. Nothing is taken on trust except a few standard axioms, the same ones ordinary mathematics uses.'));
    s.appendChild(el('div', { class: 'lp-learn' }, [
      el('div', { html: '<h3>1. Say what the words mean</h3><code>def</code> and <code>structure</code> lines define the objects: chips on a line, a matrix, a graph. Lean does not know what a “sorted arrangement” is until you tell it.' }),
      el('div', { html: '<h3>2. State the claim</h3>A <code>theorem</code> gives a name, the assumptions in brackets and the claim after the colon. Reading the statement is the most important check a person can do.' }),
      el('div', { html: '<h3>3. Prove it, step by step</h3>After <code>:= by</code> come tactics. Each one changes the <b>goal</b>, what is still left to prove, until no goal is left.' }),
      el('div', { html: '<h3>4. Lean checks everything</h3>If any step is wrong, Lean shows an error and the file does not build. <code>#print axioms</code> then shows which basic assumptions were used.' })
    ]));
    var g = el('div', { class: 'lp-glossary' });
    var groups = [], byText = {};
    Object.keys(GL).forEach(function (w) {
      var e = GL[w];
      if (e.kind !== 'symbol' && e.kind !== 'tactic') return;
      if (!byText[e.text]) { byText[e.text] = { words: [], text: e.text }; groups.push(byText[e.text]); }
      byText[e.text].words.push(w);
    });
    groups.forEach(function (gr) {
      g.appendChild(el('div', { html: gr.words.map(function (w) { return '<code>' + esc(w) + '</code>'; }).join(' ') + '<br>' + gr.text }));
    });
    s.appendChild(el('h3', { class: 'lp-gh', text: 'Common symbols and proof steps' }));
    s.appendChild(g);
    return s;
  }

  // ---------- routing ----------
  function render() {
    var hash = decodeURIComponent(location.hash.replace(/^#/, ''));
    if (hash === 'check' || hash === 'learn' || hash === 'projects') { var t = document.getElementById(hash); if (t) t.scrollIntoView(); return; }
    var slug = hash.split('/')[0];
    var path = hash.indexOf('/') >= 0 ? hash.slice(hash.indexOf('/') + 1) : null;
    var p = bySlug[slug];
    main.textContent = '';
    main.appendChild(el('header', { class: 'lp-hero' }, [
      el('h1', { text: p ? (p.status === 'external' ? 'The ' + p.id + ' Lean proof' : 'Watch the ' + p.id + ' proof being built') : 'Lean proofs, built step by step' }),
      el('p', { html: p && p.status === 'external' ? 'This proof is kept in its author’s own project, so it is not played here. You can open it there and check it yourself.' : p ? 'Pick a file, press <b>Play</b>, and the real Lean code is typed out a step at a time, with a plain-words explanation of each step beside it. Tap any coloured word in the code to see what it means.' : 'Every Lean proof on this site, shown in a code window as it is typed out step by step, with plain words beside it saying what each part means. Pick a problem to start. New to Lean? Read <a href="#learn">Lean in a minute</a> first.' })
    ]));
    var pick = el('select', { id: 'lp-select', onchange: function () { location.hash = pick.value; } }, [el('option', { value: '', text: 'Choose a problem…' })].concat(CAT.map(function (x) { return el('option', { value: x.slug, text: x.id + ' · ' + x.title, selected: p === x ? '' : null }); })));
    main.appendChild(el('div', { class: 'lp-pick' }, [el('label', { for: 'lp-select', text: 'Problem' }), pick]));
    document.title = (p ? p.id + ' Lean proof' : 'Lean proofs') + ' · OPAC and Stanley Problems';
    if (!p) {
      var sec = el('section', { class: 'lp-sec', id: 'projects' }, [el('h2', { text: 'All ' + CAT.length + ' Lean projects' }), grid()]);
      main.appendChild(sec);
      main.appendChild(learnSection());
      main.appendChild(foot());
      current = null;
      return;
    }
    current = p;
    main.appendChild(card(p));
    var vhost = el('div', { id: 'lp-viewer' });
    if (p.status === 'external') {
      main.appendChild(el('div', { class: 'lp-external' }, [
        para('David Anderson’s project keeps its Lean proof at its own home, and it has no licence that would let this site copy the files. Its ' + p.fileCount + ' Lean files (' + p.lineCount.toLocaleString('en-AU') + ' lines) are listed there with instructions for checking them.'),
        el('div', { class: 'btns' }, [ghLink(p.browse, 'Open the Lean folder on GitHub', 'lp-btn')])
      ]));
      main.appendChild(checkSection(p));
      main.appendChild(learnSection());
      main.appendChild(foot());
      return;
    }
    var body = el('div', { class: 'lp-body' });
    main.appendChild(body);
    body.appendChild(el('div', { class: 'lp-files-holder' }));
    body.appendChild(vhost);
    viewer = new LV.Viewer(vhost, { root: '', assets: '../assets/lean/' });
    main.appendChild(checkSection(p));
    main.appendChild(learnSection());
    main.appendChild(foot());
    LVgetFiles(p).then(function (list) {
      files = list;
      var full = [{ path: 'README.md', readme: true }].concat(list);
      body.replaceChild(fileList(p, full), body.firstChild);
      var start = path && full.some(function (f) { return f.path === path; }) ? path : p.headline;
      var tour = TOURS[p.slug] || {};
      var line = !path || path === p.headline ? tour.start || null : null;
      viewer.open(p, start, line).then(markCurrent);
    });
    window.scrollTo(0, 0);
  }
  function LVgetFiles(p) { return fetch('../assets/lean/projects/' + p.slug + '.json').then(function (r) { return r.json(); }).then(function (d) { return d.files; }); }
  function foot() {
    return el('footer', { class: 'lp-foot' }, [
      para('The Lean code on this page is quoted exactly from each project’s files at the commit shown; the explanations are written for this site and may simplify. Built by <code>research/tools/build_lean_viewer.py</code>. <a href="../">OPAC and Stanley Problems</a> · © 2026 Simon Watts')
    ]);
  }
  // In-page links (#check, #learn) scroll without changing the address,
  // so the problem and file stay in the address bar.
  document.addEventListener('click', function (ev) {
    var a = ev.target.closest && ev.target.closest('a[href="#check"],a[href="#learn"],a[href="#projects"]');
    if (!a) return;
    var t = document.getElementById(a.getAttribute('href').slice(1));
    if (t) { ev.preventDefault(); t.scrollIntoView({ behavior: 'smooth', block: 'start' }); }
  });
  window.addEventListener('hashchange', function () {
    var hash = decodeURIComponent(location.hash.replace(/^#/, ''));
    var slug = hash.split('/')[0];
    if (current && slug === current.slug && hash.indexOf('/') > 0) { openFile(hash.slice(hash.indexOf('/') + 1)); return; }
    render();
  });
  render();
})();
