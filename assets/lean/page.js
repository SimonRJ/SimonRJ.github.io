// The Lean page (lean/index.html). It uses the list of the problem pages: every problem is on the
// left, and choosing one shows its Lean proof beside the list. workspace.js draws the list and asks
// window.libraryView, defined at the end of this file, where each row leads and what to show.
// Addresses: /lean/#opac-001 opens a problem, /lean/#opac-001/DirectMain.lean:L48 a line of its proof.
// Data: problems.js, catalog.js (projects), summaries.js (what was proved), guide.js (notes on steps).
(function () {
  'use strict';
  const LV = window.LeanViewer, el = LV.el, esc = LV.esc;
  const PROBLEMS = window.PROBLEMS || [], SUMMARY = window.LEAN_SUMMARIES || {}, TOURS = window.LEAN_TOURS || {};
  const bySlug = {}, project = {};
  PROBLEMS.forEach(p => { bySlug[p.id.toLowerCase()] = p; });
  (window.LEAN_CATALOG || []).forEach(p => { project[p.slug] = p; });
  const withLean = PROBLEMS.filter(p => SUMMARY[p.id.toLowerCase()]);
  const motion = window.matchMedia('(prefers-reduced-motion: reduce)');
  const STANDARD = '<code>propext</code>, <code>Classical.choice</code> and <code>Quot.sound</code>';
  // The library links to these projects and keeps no copy of their source.
  const linkOnly = q => q.described || ['opac-012', 'other-05', 'other-09', 'other-12', 'stanley-11'].includes(q.slug);
  const isOwn = q => q.status !== 'external';

  // Full, conditional, external or none. Each one describes the scope recorded for that project.
  function stateOf(p) {
    const s = SUMMARY[p.id.toLowerCase()];
    return !s ? 'none' : s.hypothesis ? 'conditional' : p.leanStatus;
  }
  const LEGEND = { full: 'Complete', progress: 'Covers a part', conditional: 'Rests on an assumption', external: 'Someone else’s project', none: 'No Lean proof yet' };
  function stateLabel(p) {
    const state = stateOf(p);
    if (state === 'none') return 'None yet';
    if (state === 'full') return 'Complete';
    if (state === 'conditional') return p.leanStatus === 'external' ? 'External, conditional' : 'Conditional';
    if (state === 'progress') return 'Covers a part';
    return ['open', 'partial'].includes(p.status) ? 'External, covers a part' : 'External project';
  }

  // ---------- small helpers ----------
  function out(href, text, cls) { return el('a', { href, target: '_blank', rel: 'noopener', class: cls || null, text }); }
  // Text with <code> marks and $maths$. Everything else is plain text, so a < in a formula stays a <.
  function rich(tag, text, attrs) {
    return el(tag, attrs, text.split(/(<code>.*?<\/code>)/).map(part =>
      part.startsWith('<code>') ? el('code', { text: part.slice(6, -7) }) : part));
  }
  function typeset(node) {
    if (window.renderMathInElement) {
      try {
        window.renderMathInElement(node, { delimiters: [{ left: '$$', right: '$$', display: true }, { left: '$', right: '$', display: false }], throwOnError: false });
      } catch (e) { /* leave the TeX source visible */ }
    }
    return node;
  }
  // The parts of a long formula go side by side, or below each other on a narrow screen.
  function formulaParts(tex) {
    const parts = tex.split(/(?<=,)\\q?quad\s*|\\qquad(?=\\text)/), count = (x, sign) => x.split(sign).length;
    const whole = x => [['{', '}'], ['\\begin', '\\end'], ['\\left', '\\right']].every(([a, b]) => count(x, a) === count(x, b));
    return parts.every(whole) ? parts : [tex];
  }
  function displays(text) {
    return text.split(/(\$\$[^]*?\$\$)/).map(part => part.startsWith('$$')
      ? el('span', { class: 'ln-row' }, formulaParts(part.slice(2, -2)).map(x => el('span', { text: '$$' + x + '$$' }))) : part);
  }
  // The definitions and the statement. A displayed formula that is still too wide gets smaller.
  function maths(defs, statement) {
    const node = typeset(el('div', { class: 'formal' }, [
      el('div', { class: 'defs' }, (defs || []).map(d => el('p', null, displays(d)))), el('div', { class: 'stmt' }, displays(statement))
    ]));
    const fit = () => node.querySelectorAll('.katex-display').forEach(f => {
      f.style.fontSize = '';
      if (f.scrollWidth > f.clientWidth) f.style.fontSize = Math.max(.6, .97 * f.clientWidth / f.scrollWidth) + 'em';
    });
    let width = 0;
    new ResizeObserver(() => { if (node.clientWidth !== width) { width = node.clientWidth; fit(); document.fonts.ready.then(fit); } }).observe(node);
    return node;
  }
  function box(id, title, body, side) {
    return el('section', { class: 'problem-box ln-box', id, 'aria-label': title }, [
      el('div', { class: 'pb-head' }, [el('h2', { text: title }), side]), el('div', { class: 'pb-body' }, body)
    ]);
  }
  function para(html) { return el('p', { html }); }
  function pre(text) {
    const p = el('pre', { text });
    const b = el('button', { type: 'button', class: 'ln-copy', text: 'Copy', onclick() {
      function manual() {
        const range = document.createRange(); range.selectNodeContents(p);
        getSelection().removeAllRanges(); getSelection().addRange(range);
        b.textContent = 'Selected · copy manually';
      }
      if (!navigator.clipboard) return manual();
      navigator.clipboard.writeText(text).then(() => { b.textContent = 'Copied'; setTimeout(() => { b.textContent = 'Copy'; }, 1500); }, manual);
    } });
    return el('div', { class: 'ln-pre' }, [p, b]);
  }
  function leanCode(text) {
    const state = { depth: 0, doc: false };
    return el('pre', { class: 'ln-code', tabindex: '0', 'aria-label': 'Statement in Lean' }, text.split('\n').flatMap((line, i) => {
      const parts = LV.tokenize(line, state).map(t => t.c ? el('span', { class: t.c.split(' ').map(c => 't-' + c).join(' '), text: t.t }) : t.t);
      return i ? ['\n', ...parts] : parts;
    }));
  }

  // ---------- 1. what was proved ----------
  function provedBox(s) {
    const lean = () => el('div', { class: 'formal' }, [
      el('p', { class: 'ln-note', text: 'The same statement as Lean reads it. The proof follows it in the file.' }), leanCode(s.code)
    ]);
    const panel = el('div', { class: 'ln-panel' }, [maths(s.setup, s.maths)]);
    let side = null;
    if (s.code) {
      const buttons = [['In maths', () => maths(s.setup, s.maths)], ['In Lean', lean]].map(([text, view], i) =>
        el('button', { type: 'button', text, 'aria-pressed': String(!i), onclick(e) {
          buttons.forEach(b => b.setAttribute('aria-pressed', String(b === e.currentTarget)));
          panel.replaceChildren(view());
        } }));
      side = el('div', { class: 'seg', role: 'group', 'aria-label': 'How to show the statement' }, buttons);
    }
    const from = el('p', { class: 'src' }, [
      s.label, s.theorem ? ' · ' : null, s.theorem ? el('code', { text: s.theorem }) : null,
      s.line ? el('button', { type: 'button', class: 'ln-link', text: 'See it in the proof ↓', onclick() { openFile(s.file, s.line - 1, true); } }) : null
    ]);
    return box('proved', 'What was proved', [panel, from], side);
  }

  // ---------- 2. what is complete and what is assumed ----------
  const FLAGS = ['sorry', 'admit', 'axiom', 'native_decide'];
  function flagNote(q) {
    if (!q.flagged || !q.flagged.length) return null;
    const count = from => FLAGS.filter(k => from[k]).map(k => '<code>' + k + '</code> × ' + from[k]).join(', ');
    return 'A search of the project’s files finds ' + (q.flagged.length > 3 ? count(q.scan) :
      q.flagged.map(f => count(f) + ' in <code>' + f.path + '</code>').join(', ')) + '.';
  }
  function scopeBox(p, s, q) {
    const state = stateOf(p), checked = window.leanChecked(q);
    const summary = state === 'full' ? 'This library’s record is a complete Lean proof of the result above.'
      : state === 'progress' ? 'Lean has checked every step of the statements above. They answer only a part of the problem.'
      : isOwn(q) ? 'Lean has checked every step from the assumption to the result. The assumption itself is not proved here.'
        : checked ? 'This is someone else’s project. This library built it and checked its axioms on ' + checked + '.'
          : 'This is someone else’s project. This library has not checked its build or its axioms.';
    const group = (kind, title, items) => items && items.length ? el('div', { class: 'ln-group is-' + kind }, [
      el('h3', { text: title }), el('ul', null, items.map(x => rich('li', x)))
    ]) : null;
    const assumed = s.assumed || (state === 'full' || state === 'progress'
      ? ['No mathematical input. Lean’s axiom report lists nothing beyond its three standard axioms, ' + STANDARD + '.']
      : checked ? ['No mathematical input. For the main theorem, Lean’s axiom report lists only its three standard axioms, ' + STANDARD + '.'] : null);
    const note = flagNote(q);
    return box('scope', 'Complete and assumed', [
      el('p', { class: 'ln-lead', text: summary }),
      typeset(el('div', { class: 'ln-groups' }, [
        group('proved', 'Proved in Lean', s.proved),
        group(s.assumed ? 'assumed' : 'clear', s.hypothesis || !s.assumed ? 'Assumed' : 'Also relies on', assumed),
        group('outside', 'Not covered', s.outside)
      ])),
      s.project ? el('p', { class: 'ln-note' }, ['This theorem is part of the ', el('a', { href: '#' + s.project, text: s.project.toUpperCase() }), ' project, so the files and the build record below are the same.']) : null,
      q.dependsOn ? el('p', { class: 'ln-note' }, ['The shared proof is in ', el('a', { href: '#' + q.dependsOn.toLowerCase(), text: q.dependsOn }), '.']) : null,
      note ? rich('p', note, { class: 'ln-note' }) : null
    ]);
  }

  // ---------- 3. the files and the proof ----------
  let viewer = null, current = null, files = null, picker = null;
  function markCurrent() {
    if (!picker || !viewer) return;
    picker.label.textContent = viewer.path || 'Choose a file';
    picker.list.querySelectorAll('button').forEach(b => b.setAttribute('aria-current', String(b.dataset.path === viewer.path)));
  }
  function filePicker() {
    const label = el('span', { class: 'ln-file-name', text: 'Loading the files…' });
    const count = el('small');
    const toggle = el('button', { type: 'button', class: 'ln-file-toggle', 'aria-expanded': 'false', 'aria-controls': 'ln-files', disabled: true, onclick() { reveal(panel.hidden); } },
      [el('span', { class: 'ln-file-text' }, [el('small', { text: 'File' }), label]), count, el('span', { class: 'chev', 'aria-hidden': 'true' })]);
    const filter = el('input', { type: 'search', placeholder: 'Find a file', 'aria-label': 'Find a file', autocomplete: 'off' });
    const list = el('div', { class: 'ln-file-list' });
    const panel = el('div', { class: 'ln-files', id: 'ln-files', hidden: true }, [filter, list]);
    function reveal(open) {
      panel.hidden = !open;
      toggle.setAttribute('aria-expanded', String(open));
      const now = open && list.querySelector('[aria-current=true]');
      if (now) list.scrollTop = Math.max(0, now.offsetTop - list.clientHeight / 2);
    }
    function draw() {
      const words = filter.value.trim().toLowerCase();
      let folder = null;
      list.replaceChildren();
      files.filter(f => !words || f.path.toLowerCase().includes(words)).forEach(f => {
        const cut = f.path.lastIndexOf('/') + 1, dir = f.path.slice(0, cut);
        if (dir !== folder) { if (dir) list.append(el('p', { class: 'ln-folder', text: dir })); folder = dir; }
        list.append(el('button', { type: 'button', class: 'ln-file', 'data-path': f.path, title: f.path, onclick() { reveal(false); openFile(f.path, null, false); toggle.focus({ preventScroll: true }); } }, [
          el('span', { text: f.path.slice(cut) }), el('small', { text: f.readme ? 'notes' : LV.plural(f.lines, 'line') })
        ]));
      });
      if (!list.children.length) list.append(el('p', { class: 'ln-folder', text: 'No file matches that.' }));
      markCurrent();
    }
    filter.addEventListener('input', draw);
    const node = el('div', { class: 'ln-picker' }, [toggle, panel]);
    node.addEventListener('keydown', e => { if (e.key === 'Escape' && !panel.hidden) { e.stopPropagation(); reveal(false); toggle.focus(); } });
    return { node, label, list, ready() {
      toggle.disabled = false;
      count.textContent = LV.plural(files.length, 'file');
      filter.hidden = files.length < 13;
      draw();
    } };
  }
  function openFile(path, line, scroll) {
    if (!current || !viewer) return;
    const here = current, active = viewer;
    const hash = '#' + here.id + '/' + path + (typeof line === 'number' ? ':L' + (line + 1) : '');
    if (location.hash !== hash) history.replaceState(history.state, '', hash);
    if (!files) return;   // the address keeps the choice until the list of files arrives
    if (!files.some(f => f.path === path)) return;
    document.getElementById('ln-fallback').hidden = true;
    viewer.open(here.q, path, line).then(() => {
      if (active !== viewer || path !== viewer.path) return;
      markCurrent();
      if (line != null && viewer.steps && viewer.steps.length) {
        viewer.overlay.hidden = true;
        viewer.select(viewer.target, true);
        viewer.scrollToLine(viewer.steps[viewer.target].a, true);
      }
      if (scroll) show('ln-work');
    });
    markCurrent();
  }
  function theoremButtons(s, q) {
    const shown = [{ name: s.theorem, file: s.file, line: s.line }].concat(s.also || []);
    const rest = (q.mains || []).filter(m => m.file && m.line && !shown.some(x => x.file === m.file && x.line === m.line));
    const buttons = shown.map((x, i) => el('button', { type: 'button', class: 'ln-chip' + (i ? '' : ' main'), title: x.file + ', line ' + x.line, text: x.name, onclick() { openFile(x.file, x.line - 1, false); } }));
    let more = null;
    if (rest.length) {
      more = el('select', { class: 'ln-more', 'aria-label': 'Other listed declarations', onchange() {
        const x = rest[more.value];
        if (x) openFile(x.file, x.line - 1, false);
        more.value = '';
      } }, [el('option', { value: '', text: rest.length + ' more…' })].concat(rest.map((x, i) => el('option', { value: String(i), text: x.name }))));
    }
    return el('div', { class: 'ln-theorems', role: 'group', 'aria-label': 'Main declarations' }, [...buttons, more]);
  }
  function facts(q) {
    const rows = [
      // A project known only from a paper has no counts of its own here.
      q.fileCount ? ['Lean files', q.fileCount.toLocaleString('en-AU')] : null, q.lineCount ? ['Lines', q.lineCount.toLocaleString('en-AU')] : null,
      q.scan ? ['Theorems and lemmas', q.scan.theorems.toLocaleString('en-AU')] : null,
      q.toolchain ? ['Lean', q.toolchain.replace(/.*:v?/, '')] : null, q.mathlib ? ['Mathlib', q.mathlib] : null
    ].filter(Boolean);
    return el('dl', { class: 'ln-facts' }, rows.map(([k, v]) => el('div', null, [el('dt', { text: k }), el('dd', { text: v })])));
  }
  function downloads(q) {
    const list = [];
    if (q.zip) list.push(el('a', { class: 'ln-btn', href: q.zip, download: '', text: 'Download all files (' + LV.kb(q.zipBytes) + ')' }));
    else if (q.slug === 'opac-018') list.push(el('a', { class: 'ln-btn', href: q.archive, download: '', text: 'Download Li’s project · v1.0.0' }));
    list.push(out(q.browse, 'This version on GitHub ↗', 'ln-btn alt'));
    if (!isOwn(q)) list.push(el('a', { class: 'ln-btn alt', href: '/rights/#' + q.slug + '-code', text: 'Licence and credits' }));
    return el('div', { class: 'ln-btns' }, list);
  }
  // Further sources that the problem's record marks for this page (leanPage in problems/materials.json).
  function moreSources(p) {
    const lean = p.slots.find(x => x.kind === 'lean'), more = (lean && lean.also || []).filter(a => a.leanPage);
    return more.length ? el('p', { class: 'ln-sources' }, [el('b', { text: 'More to read' }), ...more.map(a => out(a.href, a.title + ' ↗'))]) : null;
  }
  function proofBox(p, s, q) {
    if (linkOnly(q)) return box('proof', 'Files and proof', [
      el('p', { class: 'ln-lead', text: 'This library links to the project and keeps no copy of its files. Read the source and its terms at the original host.' }), facts(q),
      q.described ? el('p', { class: 'ln-note' }, [q.described.text + ' ', out(q.described.href, q.described.title + ' ↗')]) : null,
      el('div', { class: 'ln-btns' }, [out(q.browse, 'Open the original Lean source ↗', 'ln-btn'), el('a', { class: 'ln-btn alt', href: '/rights/#' + q.slug + '-code', text: 'Licence and credits' })]),
      moreSources(p)
    ]);
    const host = el('div', { id: 'ln-viewer' });
    const instance = viewer = new LV.Viewer(host, { root: '', assets: '../assets/lean/', wordList: false, full: true });
    picker = filePicker();
    const work = el('div', { class: 'ln-work', id: 'ln-work' }, [theoremButtons(s, q), picker.node, el('p', { id: 'ln-fallback', class: 'ln-warn', hidden: true, role: 'status' }), host]);
    fetch('../assets/lean/projects/' + q.slug + '.json?v=' + q.commit.slice(0, 12)).then(res => {
      if (!res.ok) throw new Error('Missing manifest');
      return res.json();
    }).then(d => {
      if (instance !== viewer) return;
      files = isOwn(q) ? [{ path: 'GUIDE.md', readme: true }].concat(d.files) : d.files;
      picker.ready();
      loadSelection();
    }).catch(() => {
      if (instance === viewer) work.replaceChildren(el('p', { class: 'ln-warn' }, ['The project files could not be loaded. ', out(q.browse, 'Read this version on GitHub ↗')]));
    });
    return box('proof', 'Files and proof', [
      facts(q),
      q.slug === 'opac-038' ? el('p', { class: 'ln-note', text: 'The release lists 726 proof modules. Three more files handle checks, scans and replay.' }) : null,
      downloads(q), moreSources(p),
      el('p', { class: 'ln-note', html: 'Press <b>Play</b> to follow the proof step by step, or <b>Show all</b> to read the whole file. The notes explain the steps. Lean is not running in this page.' }),
      work
    ]);
  }

  // ---------- 4. how to check it yourself ----------
  function step(title, kids) { return el('li', null, [el('h3', { text: title })].concat(kids)); }
  function checkSteps(id, q) {
    if (q.slug === 'opac-018') return el('div', null, [
      para('Alex Chengyu Li · MIT licence · Lean 4.32.0-rc1. Compare the SHA-256 digest of the download before extracting it.'),
      pre('SHA-256 ' + q.commit),
      el('p', null, [out(q.repoUrl, 'Author’s archive ↗')]),
      para('The release uses absolute Windows paths. In a working copy, set packagesDir to <code>.lake/packages</code> in both lakefile.lean and lake-manifest.json and buildDir to <code>.lake/build</code> in lakefile.lean. Keep the pinned dependency revisions. Run these commands in the extracted project directory.'),
      pre('lake build RootPolytopeProjections.AxiomAudit\nlake env lean --trust=0 RootPolytopeProjections/AxiomAudit.lean\nlake env leanchecker -v RootPolytopeProjections'),
      para('Check the last declaration in <a href="#opac-018/RootPolytopeProjections/AxiomAudit.lean">AxiomAudit.lean</a>. Li reports the dependencies ' + STANDARD + '. Compare the output with the build record above.')
    ]);
    if (!isOwn(q)) return el('div', null, [
      para('Use the project’s own repository for the complete source, its dependencies and its build instructions. These links open the exact version shown here.'),
      el('div', { class: 'ln-btns' }, [out(q.browse, 'This version on GitHub ↗', 'ln-btn alt'), out(q.archive, 'Download it as a zip from GitHub ↗', 'ln-btn alt')])
    ]);
    const version = q.toolchain.replace(/.*:v?/, ''), check = q.check || 'AxiomCheck.lean', tour = TOURS[q.slug] || {};
    const get = [para('The zip holds the Lean files and build settings for commit <code>' + q.commit.slice(0, 12) + '</code>. Unzip it and open a terminal in the <code>' + (q.root.startsWith('research/') ? q.root.slice(9) : q.slug) + '</code> folder.')];
    if (q.repo && !q.local) get.push(para('Or clone the repository and check out the same version.'),
      pre('git clone --filter=blob:none https://github.com/' + q.repo + '\ncd ' + q.repo.split('/')[1] + '\ngit checkout --detach ' + q.commit + (q.root ? '\ncd ' + q.root : '')));
    const build = [];
    if (q.usesMathlib || q.dependsOn) build.push(para('Fetch the ready-made parts of Mathlib.'), pre('lake exe cache get'));
    build.push(para('Build the project and read the log, including any warning about a placeholder or a missing proof.'), pre('lake build'));
    const axioms = [para('Run the checks in <code>' + esc(check) + '</code>.'), pre(q.checkCmd || 'lake env lean ' + check),
      para('Look for nothing beyond ' + STANDARD + '. A dependency on <code>sorryAx</code> means that a step is missing. Look into any other axiom.')];
    if (tour.realAxioms) axioms.push(para('The project records this output for four of its results.'), pre(tour.realAxioms));
    const steps = [
      step('Get the files', get),
      step('Install Lean', [para('Follow the <a href="https://lean-lang.org/install/" target="_blank" rel="noopener">Lean installation guide</a>. The tool <b>elan</b> reads <code>lean-toolchain</code> and picks the right version. In the project folder your terminal should report Lean ' + esc(version) + '.'), pre('lean --version')]),
      step('Build the project', build), step('Check the axioms', axioms),
      step('Compare the claim', [para('Compare the definitions, the wording and the assumptions with the <a href="/problems/' + id + '.html">problem</a>. An axiom report leaves out assumptions that a theorem takes as inputs.')])
    ];
    if (q.slug === 'opac-001') steps.push(step('Replay the kernel checks', [para('Use the Git checkout above. This script builds the files without Lake and replays every module with leanchecker.'), pre('bash verify.sh')]));
    if (['opac-038', 'stanley-22', 'other-03', 'other-04'].includes(q.slug)) steps.push(step('Replay the kernel checks', [
      para('Use the Git checkout above for <a href="' + esc(q.browse.replace('/tree/', '/blob/')) + '/modules.txt" target="_blank" rel="noopener">modules.txt</a>. Replay checks the listed modules against a fresh environment. Read how many declarations were replayed and how many were skipped.'),
      pre(q.slug === 'stanley-22' ? 'lake env lean -s131072 --run Replay.lean modules.txt' : (q.slug === 'opac-038' ? 'lake env lean ScanAll.lean\n' : '') + 'lake env lean --run CheckReplay.lean modules.txt')
    ]));
    steps.push(step('Look at single steps', [para('Open a file in VS Code with the Lean 4 extension to see what is left to prove after each step. Independent checkers such as <a href="https://github.com/ammkrn/nanoda_lib" target="_blank" rel="noopener">nanoda</a> or <a href="https://arxiv.org/abs/2403.14064" target="_blank" rel="noopener">Lean4Lean</a> are another route for compatible exported proofs.')]));
    return el('ol', { class: 'ln-steps' }, steps);
  }
  function recordBox(id, q) {
    const record = el('div', { id: 'verification-evidence' });
    window.renderLeanEvidence(record, q);
    return box('record', 'Build record', [record, linkOnly(q) ? null :
      el('details', { class: 'ln-check', id: 'check' }, [el('summary', { text: 'Check it on your own computer' }), checkSteps(id, q)])]);
  }

  // ---------- the page for one problem ----------
  function metric(label, value, href, cls) {
    return el('div', { class: 'metric' }, [el('span', { class: 'metric-label', text: label }),
      href ? el('a', { class: 'metric-value', href, text: value }) : el('b', { class: 'metric-value ' + (cls || ''), text: value })]);
  }
  function top(p, third, links, lead) {
    const slash = () => el('span', { 'aria-hidden': 'true', text: '/' });
    return [
      el('div', { class: 'crumbs' }, [el('span', { text: 'Lean projects' }), slash(), el('span', { text: p.topic }), slash(), el('span', { class: 'mono', text: p.id })]),
      el('section', { class: 'hero' }, [
        el('h1', { html: window.titleHtml(p.title) }),
        el('section', { class: 'evidence-line', 'aria-label': 'Status' }, [
          metric('Problem', p.label, null, 't-' + p.status), metric('Lean proof', stateLabel(p), null, 'ln-is-' + stateOf(p)), third
        ]),
        el('nav', { class: 'record-links', 'aria-label': 'Jump to' }, links.map(([text, href]) => el('a', { href, text }))),
        lead
      ])
    ];
  }
  function leanPage(p, id, s) {
    const q = project[s.project || id], tour = TOURS[id] || {};
    const words = s.plain ? esc(s.plain) : tour.lead || esc(q.lead || '');
    // The main theorem always has a note in the viewer. Most other steps are explained automatically.
    const notes = (TOURS[q.slug] = TOURS[q.slug] || {}).notes = TOURS[q.slug].notes || {};
    if (s.theorem && !notes[s.theorem]) notes[s.theorem] = { title: s.label, text: words };
    current = { id, s, q };
    return [
      ...top(p, metric('Build checked', window.leanChecked(q) || 'Not by this library', '#record'),
        [['What was proved', '#proved'], ['Complete and assumed', '#scope'], ['Files and proof', '#proof'], ['Build record', '#record'], ['Problem page', p.page]],
        el('p', { class: 'record-summary', html: words })),
      provedBox(s), scopeBox(p, s, q), proofBox(p, s, q), recordBox(id, q)
    ];
  }
  const WAITING = {
    open: 'The problem is still open, so there is no full solution for Lean to check yet.',
    partial: 'The problem is partly solved. This library lists no Lean proof of the solved parts.',
    pending: 'An answer has been put forward. This library lists no Lean proof of it.',
    solved: 'The problem has been solved on paper. This library lists no Lean proof of the solution.',
    disproved: 'The problem has been answered on paper. This library lists no Lean proof of the answer.'
  };
  function waitingPage(p) {
    const f = p.statement.formal, at = PROBLEMS.indexOf(p);
    const next = PROBLEMS.slice(at + 1).concat(PROBLEMS.slice(0, at)).find(x => withLean.includes(x));
    return [
      ...top(p, metric('First posed', String(p.history.posed_year)), [['The question', '#question'], ['Problem page', p.page]], null),
      box('waiting', 'No Lean proof yet', [
        el('p', { class: 'ln-lead', text: WAITING[p.status] || WAITING.open }),
        el('div', { class: 'ln-btns' }, [el('a', { class: 'ln-btn', href: p.page, text: 'Open the problem page' }), el('a', { class: 'ln-btn alt', href: '#' + next.id.toLowerCase(), text: 'Next Lean proof · ' + next.id })])
      ]),
      box('question', 'The question', [maths(f.definitions, f.statement)])
    ];
  }
  function pager(p) {
    const at = PROBLEMS.indexOf(p), n = PROBLEMS.length;
    const side = (x, text) => el('a', { href: '#' + x.id.toLowerCase() }, [el('span', { text }), x.id]);
    return el('nav', { class: 'pager', 'aria-label': 'Next and previous problems' }, [side(PROBLEMS[(at + n - 1) % n], '← Previous'), side(PROBLEMS[(at + 1) % n], 'Next →')]);
  }

  // ---------- addresses ----------
  const SECTIONS = ['proved', 'scope', 'proof', 'record', 'check', 'question', 'waiting', 'verification-evidence', 'main'];
  function route() {
    let hash;
    try { hash = decodeURIComponent(location.hash.slice(1)); } catch (_) { hash = ''; }
    const cut = hash.indexOf('/'), path = cut < 0 ? '' : hash.slice(cut + 1), line = /:L([1-9]\d*)$/.exec(path);
    const id = (cut < 0 ? hash : hash.slice(0, cut)).toLowerCase(), file = line ? path.slice(0, -line[0].length) : path;
    // Old addresses of our own projects' notes end in README.md.
    const own = (window.LEAN_CATALOG || []).some(q => q.slug === id && isOwn(q));
    return { id, path: own && file === 'README.md' ? 'GUIDE.md' : file, line: line ? Number(line[1]) - 1 : null };
  }
  function show(id) {
    const node = document.getElementById(id);
    if (!node) return false;
    if (node.tagName === 'DETAILS') node.open = true;
    node.tabIndex = -1;
    node.focus({ preventScroll: true });
    node.scrollIntoView({ behavior: motion.matches ? 'auto' : 'smooth', block: 'start' });
    return true;
  }
  // Only files in the project's list can be opened.
  function loadSelection() {
    const r = route(), { id, s, q } = current, asked = r.id === id && r.path;
    const f = asked && files.find(x => x.path === r.path);
    const wrong = asked && (!f || r.line != null && (!f.lines || r.line >= f.lines));
    const fallback = document.getElementById('ln-fallback');
    fallback.hidden = !wrong;
    if (wrong) fallback.textContent = 'That file or line is not in this version. The main theorem is shown instead.';
    if (f && !wrong) { openFile(f.path, r.line, true); return; }
    viewer.open(q, s.file, s.line - 1).then(markCurrent);
    if (wrong) show('ln-work');
  }
  // Moving to a part of the page keeps the problem, the file and the line in the address bar.
  document.addEventListener('click', e => {
    if (e.ctrlKey || e.metaKey || e.shiftKey || e.altKey || e.defaultPrevented) return;
    const a = e.target.closest && e.target.closest('a[href^="#"]');
    if (a && SECTIONS.includes(a.hash.slice(1)) && show(a.hash.slice(1))) e.preventDefault();
  });

  // ---------- the list ----------
  let onlyLean = false, drawn = null;
  const first = withLean[0].id.toLowerCase();
  window.libraryView = {
    section: 'lean',
    href: p => '#' + p.id.toLowerCase(),
    dot: p => 'l-' + stateOf(p),
    note: p => LEGEND[stateOf(p)],
    wanted: p => !onlyLean || withLean.includes(p),
    // Names of theorems and projects can be searched as well.
    text(p) {
      const id = p.id.toLowerCase(), s = SUMMARY[id], q = s && project[s.project || id];
      return s ? [s.label, s.theorem, q.repo, q.lead, (TOURS[id] || {}).lead, ...(q.mains || []).map(m => m.name)].join(' ') : '';
    },
    tools(redraw) {
      const button = (text, value) => el('button', { type: 'button', text, 'aria-pressed': String(onlyLean === value), onclick() { onlyLean = value; redraw(); } });
      return el('div', { class: 'list-tools' }, [
        el('div', { class: 'seg', role: 'group', 'aria-label': 'Which problems to list' }, [button('All ' + PROBLEMS.length, false), button('With Lean ' + withLean.length, true)]),
        el('ul', { class: 'list-key', 'aria-label': 'What the dots mean' }, Object.keys(LEGEND).map(k => el('li', null, [el('span', { class: 'dot l-' + k }), LEGEND[k]])))
      ]);
    },
    // The problem in the address. Without one, the first problem that has a Lean proof.
    current() { const id = route().id; return bySlug[id] ? id : drawn || first; },
    // Draws the problem and says whether the page changed.
    render(main, p, footer) {
      const id = p.id.toLowerCase();
      if (id === drawn) {
        if (SECTIONS.includes(route().id)) show(route().id);
        else if (files) loadSelection();
        return false;
      }
      if (viewer) viewer.stop();
      viewer = files = picker = current = null;
      drawn = id;
      document.title = p.id + ' · Lean project · Combinatorics Library';
      const s = SUMMARY[id];
      main.replaceChildren(...(s ? leanPage(p, id, s) : waitingPage(p)), pager(p), footer);
      return true;
    }
  };
})();
