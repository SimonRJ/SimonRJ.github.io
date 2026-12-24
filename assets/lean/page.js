// The Lean page (lean/index.html): pick a project, pick a file, watch it
// being built, and learn how to check it yourself.
(function () {
  'use strict';
  const linkOnly = p => ["opac-012","other-05","other-09","other-12","stanley-11"].includes(p.slug);
  var CAT = window.LEAN_CATALOG || [];
  var GL = window.LEAN_GLOSSARY || {};
  var TOURS = window.LEAN_TOURS || {};
  var LV = window.LeanViewer, el = LV.el, esc = LV.esc;
  var bySlug = {};
  CAT.forEach(function (p) { bySlug[p.slug] = p; });
  CAT.filter(p=>p.status==='external' && p.headline).forEach(p=>{
    const tour=TOURS[p.slug] ||= {};
    tour.lead ||= esc(p.lead || '');
    if(p.slug==='other-05') tour.notes={
      classification:{title:'Which posets clear the threshold?',text:'The equivalence separates the tight ordinal sums from the remaining posets. For every remaining poset, some incomparable pair appears in each order more than 3337 times per 10,000 extensions.'},
      gap:{title:'Use the forward implication',text:'The assumption nott excludes the tight family. The .mp projection takes the forward direction of classification and returns a pair together with both strict inequalities.'},
      width_three_or_more:{title:'Three incomparable elements',text:'The width hypothesis rules out the tight family. The theorem uses the same checked certificate to obtain a strict improvement over one third.'},
      LogConcavity:{title:'The remaining mathematical assumption',text:'The counts of extensions with three consecutive positive rank differences must satisfy the log-concavity inequality. The final proof accepts this statement as the parameter ks.'},
      checked:{title:'Verify the certificate',text:'The combined check requires both valid entries and complete coverage of the required keys. native_decide runs compiled code, which extends the trust assumptions beyond the Lean kernel.'}
    };
    if(p.slug==='stanley-11') tour.notes={
      admissible_count:{title:'From a count to a coefficient',text:'The rule counts passing words. The equality places that natural number in the integers and identifies it with the coefficient defined independently by divided differences.'},
      admissible_product:{title:'Working in one rank',text:'The hypotheses bound the support of each input. Once the common rank is large enough, the counting formula expands the product in that ring.'},
      incidence_rank:{title:'Why a binary matrix works',text:'Each row or column represents a placement choice. The proof uses the rank over the two-element field as an integer, retaining the whole coefficient, including even values.'}
    };
    const m=p.mains[0];
    if(m){
      tour.start=m.name;
      tour.notes ||= {};
      tour.notes[m.name] ||={title:m.name,text:tour.lead};
    }
  });
  var main = document.getElementById('lp-main');
  var STATUS = {
    full: ['Complete', 'The register records a complete formalisation of the result described here.'],
    conditional: ['Conditional', 'The formal proof depends on mathematical inputs stated as hypotheses.'],
    progress: ['In progress', 'The archived argument leaves proof obligations open.'],
    external: ['External', 'The viewer reads selected files from the pinned external revision. The library has not verified this build.']
  };
  // Scope is specific to the revision displayed. Recorded status is separate from CI.
  var SCOPE = {
    'opac-001': 'Theorem 1.1 of the preprint. OPAC5 and OPAC7 cover every size. The files shown are the signed construction. The boundary rule, the strip rule and the optimality results have separate projects in the repository.',
    'opac-005': 'The proof follows Xiong’s §§2–4. The sharper nine-factor results in §§5–6 lie outside its scope.',
    'opac-006': 'Klivans–Liscio, Theorem 3.13. The formal statement also specifies each chip’s final position.',
    'opac-007': 'Klivans–Liscio, Theorem 3.2 with r = 2. The formal statement specifies each chip’s final position.',
    'opac-009': 'The two-row cone includes repeated parts. The proof establishes both directions of White’s nesting criterion.',
    'opac-021': 'Lu’s Corollary 7.1 concerns the partitions for permutations. The additional requirement of a direct proof is assessed by reading the argument.',
    'opac-022': 'Lu’s Theorem 2.1 uses a poset with extra data. Its application to permutations yields Corollary 7.1.',
    'opac-034': 'Ervin–Jackson, Theorem 3.3. The same project supplies Corollary 3.4 for nonempty Banff quivers.',
    'opac-035': 'Ervin–Jackson, Corollary 3.4. Nonemptiness is an explicit restriction.',
    'opac-038': 'Theorem A uses a fixed length constant of 4/5. The extension to the full parameter range in Proposition 2 remains conditional. The earlier disproof only needs arbitrarily large degrees.',
    'stanley-05': 'Doolittle and Goeckner’s example rules out even a partition without the restriction on lower endpoints.',
    'stanley-06': 'The witness is the complex C₃ in Duval, Goeckner, Klivans and Martin, Theorem 3.5.',
    'stanley-20': 'This checks one of Stembridge’s ten-element examples. Brändén found the first counterexamples.',
    'stanley-22': 'Two examples disprove the universal claim. The proof defines Schur positivity via the bialternant formula and reduces a necessary condition to four variables.',
    'stanley-24': 'The formalisation includes the stronger multivariate real-stability result of Brändén, Haglund, Visontai and Wagner.',
    'other-01': 'The proof starts with the height-function graph. The correspondence with physical crease patterns is outside the formalisation.',
    'other-02': 'Both <code>GuptaInputs</code> and <code>TransferTables</code> are hypotheses of <code>degree_eight_remainder_bound</code>. The paper supplies the supporting arguments separately.'
  };
  var viewer, current, files;
  var motion = window.matchMedia('(prefers-reduced-motion: reduce)');
  function statusBadge(st) { return el('span', { class: 'lp-status ' + st, text: STATUS[st][0] }); }
  function ghLink(href, text, cls) { return el('a', { href: href, target: '_blank', rel: 'noopener', class: cls || null, text: text }); }
  function normalise(q) { return q.normalize('NFKD').replace(/[\u0300-\u036f]/g, '').toLowerCase().replace(/[^a-z0-9]+/g, ' ').trim(); }

  function grid() {
    var status = 'all';
    var buttons = el('div', { class: 'lp-tabs', role: 'group', 'aria-label': 'Formalisation status' });
    var query = el('input', { type: 'search', placeholder: 'Search projects or theorems', 'aria-label': 'Search projects or theorems', autocomplete: 'off' });
    var result = el('p', { class: 'lp-count', role: 'status' });
    var g = el('div', { class: 'lp-grid' });
    var reset = el('button', { type: 'button', class: 'lp-clear', text: 'Clear filters', onclick: function () { query.value = ''; select('all'); query.focus(); } });
    var items = CAT.map(function (p) {
      var t = TOURS[p.slug] || {};
      var tile = el('a', { class: 'lp-tile', href: '#' + p.slug }, [
        el('span', { class: 'lp-tile-line' }, [el('span', { class: 'mono id', text: p.id }), statusBadge(p.status)]),
        el('b', { text: p.title }),
        el('span', { class: 'lp-tile-lead', html: t.lead || '' }),
        el('span', { class: 'lp-tile-foot' }, [el('small', { text: p.status === 'external' ? p.repo : LV.plural(p.fileCount, 'Lean file') + ' · Lean ' + p.toolchain.replace(/.*:v?/, '') }), el('span', { 'aria-hidden': 'true', text: '→' })])
      ]);
      g.appendChild(tile);
      return { node: tile, slug: p.slug, status: p.status, index: normalise([p.id, p.title, t.lead, SCOPE[p.slug], (p.mains || []).map(function (m) { return m.name; }).join(' ')].join(' ')) };
    });
    function draw() {
      var n = 0, words = normalise(query.value).split(' '), id = window.libraryProblemId(query.value);
      items.forEach(function (i) {
        var matches = id ? id === i.slug : words.every(function (w) { return i.index.includes(w); });
        i.node.hidden = !(status === 'all' || status === i.status) || !matches;
        if (!i.node.hidden) n++;
      });
      result.textContent = n ? LV.plural(n, 'project') : 'No projects match these filters.';
      reset.hidden = !query.value && status === 'all';
    }
    function select(key) {
      status = key;
      Array.from(buttons.children).forEach(function (b) { b.setAttribute('aria-pressed', String(b.value === status)); });
      draw();
    }
    ['all'].concat(Object.keys(STATUS)).forEach(function (key) {
      var n = items.filter(function (i) { return key === 'all' || key === i.status; }).length;
      buttons.appendChild(el('button', { type: 'button', value: key, onclick: function () { select(key); } }, [
        key === 'all' ? 'All' : STATUS[key][0], el('span', { text: String(n) })
      ]));
    });
    query.addEventListener('input', draw);
    select('all');
    return el('section', { class: 'lp-directory', id: 'projects', 'aria-label': 'Lean projects' }, [
      el('div', { class: 'lp-tools' }, [buttons, query]),
      el('div', { class: 'lp-result' }, [result, reset]), g
    ]);
  }

  // The highlighted declaration is the one associated with the problem as stated.
  function keyDeclarations(p) {
    var t = TOURS[p.slug] || {}, list = (p.mains || []).filter(function (m) { return m.file && m.line; });
    var key = p.slug === 'opac-038' ? ['every_degree_limits','eventual_trace_limits','eventual_raw_and_miller','disproof'] : [t.start];
    var selected = key.map(function (name) {
      return list.find(function (m) { return m.name.split('.').pop() === name; }) ||
        (name && name === t.start ? { name: name, file: p.headline } : null);
    }).filter(Boolean);
    return selected.concat(list.filter(function (m) { return !key.includes(m.name.split('.').pop()); }));
  }
  function card(p) {
    var t = TOURS[p.slug] || {};
    var note = (p.slug==='opac-018' && p.commit==='fdda2ac67da20bd4fd7d8e775cdd1d85185179002b316371316e8eb7d780cf38' ? 'Li’s release passed a local Lean build, axiom audit and kernel replay on 21 December 2026. See the verification record below.' : STATUS[p.status][1]) + (SCOPE[p.slug] ? ' ' + SCOPE[p.slug] : '') + (p.dependsOn ? ' The shared proof is in <a href="#' + esc(p.dependsOn.toLowerCase()) + '">' + esc(p.dependsOn) + '</a>.' : '') + flagNote(p);
    var left = el('div', null, [
      el('div', { class: 'lp-meta' }, [el('span', { class: 'mono', text: p.id }), statusBadge(p.status)]),
      el('h1', { text: p.title }),
      el('p', { class: 'lead', html: t.lead || '' }),
      el('p', { class: 'lp-statusnote', html: note })
    ]);
    if (linkOnly(p)) {
      left.querySelector('.lp-statusnote').textContent = 'External project. Read the source and its terms at the original host.';
      left.appendChild(ghLink(p.browse,'Open original Lean source ↗','lp-btn'));
      return left;
    }
    var entries = keyDeclarations(p);
    if (entries.length) {
      var m = el('div', { class: 'lp-mains' }, [el('span', { text: 'Declarations' })]);
      entries.slice(0, 4).forEach(function (x, i) {
        var name = x.name.split('.').pop();
        var text = p.slug === 'opac-038' && name === 'every_degree_limits' ? 'Theorem A · ' + name : name;
        m.appendChild(el('button', { type: 'button', class: 'lp-chip' + (i ? '' : ' primary'), title: x.name + ' · ' + x.file + (x.line ? ', line ' + x.line : ''), text: text, onclick: function () {
          openFile(x.file, x.line ? x.line - 1 : name, true);
        } }));
      });
      if (entries.length > 4) {
        var more = el('select', { 'aria-label': 'Jump to any listed declaration', class: 'lp-more', onchange: function () {
          if (more.value === '') return;
          var x = entries[Number(more.value)];
          openFile(x.file, x.line ? x.line - 1 : x.name.split('.').pop(), true);
          more.value = '';
        } }, [el('option', { value: '', text: 'All listed (' + entries.length + ')' })].concat(entries.map(function (x, i) {
          return el('option', { value: String(i), text: x.name });
        })));
        m.appendChild(more);
      }
      left.appendChild(m);
    }
    var side = el('div', { class: 'lp-side' }, [
      el('a', { href: '../problems/' + p.slug + '.html', text: 'Problem and references' }),
      ghLink(p.browse, 'Source · ' + (p.release || p.commit.slice(0, 7)) + ' ↗'),
      el('a', { href: '#verification-evidence', text: 'Verification record ↓' }),
      el('a', { href: '#check', text: 'Reproduce the checks ↓' })
    ]);
    var facts = el('div', { class: 'facts' }, [
      el('span', { text: LV.plural(p.fileCount, 'Lean file') }),
      el('span', { text: p.lineCount.toLocaleString('en-AU') + ' lines' }),
      el('span', { text: p.scan.theorems.toLocaleString('en-AU') + ' theorem and lemma declarations in source' }),
      p.toolchain ? el('span', { text: 'Lean ' + p.toolchain.replace(/.*:v?/, '') }) : null,
      p.mathlib ? el('span', { text: 'Mathlib ' + p.mathlib }) : null
    ]);
    if (p.slug === 'opac-038') facts.appendChild(el('span', { text: 'The release lists 726 proof modules. Three additional files handle checks, scans and replay.' }));
    return el('section', { class: 'lp-card' }, [left, side, facts]);
  }
  function flagNote(p) {
    if (!p.flagged || !p.flagged.length) return '';
    if (p.flagged.length>3) return ' Source scan of the displayed files: '+['sorry','admit','axiom','native_decide'].map(k=>k+' × '+p.scan[k]).join(', ')+'.';
    return ' The source scan found ' + p.flagged.map(function (f) { return Object.keys(f).filter(function (k) { return k !== 'path'; }).map(function (k) { return f[k] + ' ' + esc(k); }).join(', ') + ' in <code>' + esc(f.path) + '</code>'; }).join(', ') + '.' +
      '';
  }

  function fileList(p, list) {
    var box = el('nav', { class: 'lp-files', 'aria-label': 'Files in ' + p.id });
    var toggle = el('button', { type: 'button', class: 'lp-files-toggle', 'aria-expanded': 'false', onclick: function () { var c = box.classList.toggle('closed'); toggle.setAttribute('aria-expanded', String(!c)); } }, [el('span', { text: 'Source & notes (' + list.length + ')' }), el('span', { 'aria-hidden': 'true', text: '▾' })]);
    var filter = el('input', { type: 'search', placeholder: 'Filter files', 'aria-label': 'Filter files' });
    var holder = el('div', { class: 'lp-filelist' });
    box.appendChild(toggle);
    box.appendChild(el('h3', { text: 'Source & notes (' + list.length + ')' }));
    if (list.length > 12) box.appendChild(filter);
    box.appendChild(holder);
    box.classList.add('closed');
    function draw() {
      holder.textContent = '';
      var q = filter.value.toLowerCase();
      var lastDir = null, shown = 0;
      list.forEach(function (f) {
        if (q && f.path.toLowerCase().indexOf(q) < 0) return;
        shown++;
        var dir = f.path.indexOf('/') >= 0 ? f.path.slice(0, f.path.lastIndexOf('/') + 1) : '';
        if (dir !== lastDir) { if (dir) holder.appendChild(el('div', { class: 'lp-folder', text: dir })); lastDir = dir; }
        var star = f.path === p.headline;
        var b = el('button', { type: 'button', class: 'lp-file', 'data-path': f.path, title: f.path, onclick: function () { openFile(f.path, null, true); if (window.matchMedia('(max-width:900px)').matches) { box.classList.add('closed'); toggle.setAttribute('aria-expanded','false'); } } }, [
          el('span', null, [star ? el('span', { class: 'star', title: 'Start here', text: '★ ' }) : null, f.path.split('/').pop()]),
          el('small', { text: f.readme ? 'notes' : f.lines + ' lines' })
        ]);
        holder.appendChild(b);
      });
      if (!shown) holder.appendChild(el('p', { class: 'small', text: 'No file matches that.' }));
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
    if (!current || !viewer) return;
    var proj = current, active = viewer;
    var h = '#' + current.slug + '/' + path + (typeof line === 'number' ? ':L' + (line + 1) : '');
    if (location.hash !== h) history.replaceState(null, '', h);
    if (!files) return; // queued in the URL until the manifest arrives
    if (!files.some(function (f) { return f.path === path; })) return;
    document.getElementById('lp-fallback').hidden = true;
    viewer.open(current, path, line).then(function () {
      if (active !== viewer || proj !== current || path !== viewer.path) return;
      markCurrent();
      if (line != null && viewer.steps && viewer.steps.length) {
        viewer.overlay.hidden = true;
        viewer.select(viewer.target, true);
        viewer.scrollToLine(viewer.steps[viewer.target].a, true);
      }
      if (scroll) document.getElementById('lp-viewer').scrollIntoView({ behavior: motion.matches ? 'auto' : 'smooth', block: 'start' });
    });
    markCurrent();
  }

  // ---------- how to check it yourself ----------
  function pre(text) {
    var p = el('pre', { text: text });
    var b = el('button', { type: 'button', class: 'lp-copy', text: 'Copy', onclick: function () { function manual() {
      var range = document.createRange(); range.selectNodeContents(p);
      window.getSelection().removeAllRanges(); window.getSelection().addRange(range);
      b.textContent = 'Selected · copy manually';
    }
    if (!navigator.clipboard) return manual();
    navigator.clipboard.writeText(text).then(function () { b.textContent = 'Copied'; setTimeout(function () { b.textContent = 'Copy'; }, 1500); }, manual); } });
    return el('div', null, [b, p]);
  }
  function step(title, kids) { return el('li', null, [el('h3', { text: title })].concat(kids)); }
  function para(html) { return el('p', { html: html }); }
  function checkSection(p) {
    var s = el('section', { class: 'lp-sec', id: 'check' });
    s.appendChild(el('h2', { text: 'Reproduce the checks' }));
    if (p.slug==='opac-018') {
      s.appendChild(para('Alex Chengyu Li · MIT licence · Lean 4.32.0-rc1. Compare the SHA-256 digest of the download before extracting it.'));
      s.appendChild(el('a',{class:'lp-btn',href:p.archive,download:''},['Download Li’s Lean project · v1.0.0']));
      s.appendChild(ghLink(p.repoUrl,'Author’s archive ↗','lp-btn'));
      s.appendChild(pre('SHA-256 '+p.commit));
      s.appendChild(para('The release uses absolute Windows paths. In a working copy, set packagesDir to <code>.lake/packages</code> in both lakefile.lean and lake-manifest.json and buildDir to <code>.lake/build</code> in lakefile.lean. Keep the pinned dependency revisions. Run these commands in the extracted project directory.'));
      s.appendChild(pre('lake build RootPolytopeProjections.AxiomAudit\nlake env lean --trust=0 RootPolytopeProjections/AxiomAudit.lean\nlake env leanchecker -v RootPolytopeProjections'));
      s.appendChild(para('Check the last declaration in <a href="#opac-018/RootPolytopeProjections/AxiomAudit.lean">AxiomAudit.lean</a>. Li reports the dependencies propext, Classical.choice and Quot.sound. Compare the output with the verification record above.'));
      return s;
    }
    if (p.slug==='other-05') {
      s.appendChild(para('Download the NOTT native_decide release from the pinned GitHub revision. Compare the archive digest and follow its README using Lean 4.19.0. The viewer includes the proof files locally and retrieves large certificate files individually from this archive.'));
      s.appendChild(ghLink(p.archive,'Download NOTT-native-decide.zip','lp-btn'));
      s.appendChild(pre('SHA-256 '+p.archiveDigest));
      s.appendChild(pre('lean --run Recheck.lean fresh-build 3'));
      return s;
    }
    if (p.archiveOnly) {
      s.appendChild(para('Thomas Lam’s archive includes the build instructions, Audit.lean and verification.txt. Compare the SHA-256 digest before reproducing the checks.'));
      s.appendChild(ghLink(p.archive,'Download the university archive','lp-btn'));
      s.appendChild(pre('SHA-256 '+p.commit));
      return s;
    }
    if (p.status === 'external') {
      s.appendChild(para('Use the upstream repository for the complete source, dependencies and build instructions. ' + 'This page links to the exact version the site refers to.'));
      s.appendChild(el('div', { class: 'btns' }, [ghLink(p.browse, 'This exact version on GitHub', 'lp-btn'), ghLink(p.archive, 'Download it as a zip from GitHub', 'lp-btn alt')]));
      return s;
    }
    var ver = p.toolchain.replace(/.*:v?/, '');
    var dir = p.slug;
    var chk = p.check || 'AxiomCheck.lean';
    var tour = TOURS[p.slug] || {};
    s.appendChild(para('Use a clean checkout of the pinned revision. Inspect the theorem and its hypotheses alongside the original question, then compare the build log and axiom dependencies. Playback is an annotated reading of the source. It does not run Lean in the browser.'));
    var ol = el('ol', { class: 'lp-steps' });
    var dl = [ el('a', { class: 'lp-btn', href: p.zip, download: '' }, ['Download ' + p.zip.split('/').pop() + ' (' + LV.kb(p.zipBytes) + ')']), ghLink(p.browse, 'This exact version on GitHub (' + p.commit.slice(0, 7) + ')', 'lp-btn alt') ];
    var getKids = [para('The source zip contains Lean files and build configuration for commit <code>' + p.commit.slice(0, 12) + '</code>. Unzip it and open a terminal in the <code>' + dir + '</code> folder.'), el('div', { class: 'btns' }, dl)];
    if (p.repo && !p.local) {
      getKids.push(para('Alternatively, clone the repository and check out the same revision.'));
      getKids.push(pre('git clone https://github.com/' + p.repo + '\ncd ' + p.repo.split('/')[1] + '\ngit checkout --detach ' + p.commit + (p.root ? '\ncd ' + p.root : '')));
    }
    ol.appendChild(step('Get the files', getKids));
    ol.appendChild(step('Install Lean', [
      para('Follow the <a href="https://lean-lang.org/install/" target="_blank" rel="noopener">Lean installation guide</a> for your platform. The toolchain manager <b>elan</b> reads <code>lean-toolchain</code>. Check that your terminal reports Lean ' + esc(ver) + ' in the project folder.'),
      pre('lean --version')
    ]));
    var build = [];
    if (p.usesMathlib || p.dependsOn) build.push(para('Fetch the precompiled Mathlib dependencies.'), pre('lake exe cache get'));
    build.push(para('Build the configured targets and inspect the log, including warnings about placeholders or missing proofs.'), pre('lake build'));
    ol.appendChild(step('Build the project', build));
    var checks = [
      para('Run the dependency checks in <code>' + esc(chk) + '</code>.'),
      pre(p.checkCmd || ('lake env lean ' + chk)),
      para('Look for a subset of <code>propext</code>, <code>Classical.choice</code> and <code>Quot.sound</code>. A dependency on <code>sorryAx</code> indicates a placeholder. Investigate any additional axioms.')
    ];
    if (tour.realAxioms) checks.push(para('The project records this output for four of its results.'), pre(tour.realAxioms));
    ol.appendChild(step('Check the axioms', checks));
    var stmt = [para('Compare the definitions, quantifiers and premises with the <a href="../problems/' + p.slug + '.html">problem statement</a>. An axiom list can omit assumptions supplied as arguments to a theorem.')];
    if (SCOPE[p.slug]) stmt.push(para(SCOPE[p.slug]));
    ol.appendChild(step('Review the claim', stmt));
    if (p.slug === 'opac-001') ol.appendChild(step('Replay the kernel checks', [para('Use the Git checkout above. This script builds the files without Lake and replays every module with leanchecker.'), pre('bash verify.sh')]));
    if (p.slug === 'opac-038' || p.slug === 'stanley-22') {
      ol.appendChild(step('Replay the kernel checks', [
        para('Use the Git checkout above for <a href="' + esc(p.browse.replace('/tree/','/blob/')) + '/modules.txt" target="_blank" rel="noopener">modules.txt</a>. Replay checks the listed modules against a fresh environment. Review the counts of replayed and skipped declarations.'),
        pre(p.slug === 'opac-038' ? 'lake env lean ScanAll.lean\nlake env lean --run CheckReplay.lean modules.txt' : 'lake env lean -s131072 --run Replay.lean modules.txt')
      ]));
    }
    ol.appendChild(step('Inspect individual steps', [
      para('Open a file in VS Code with the Lean 4 extension to inspect live goals and messages. Independent checkers such as <a href="https://github.com/ammkrn/nanoda_lib" target="_blank" rel="noopener">nanoda</a> or <a href="https://arxiv.org/abs/2403.14064" target="_blank" rel="noopener">Lean4Lean</a> provide another route for compatible exported proof terms.')
    ]));
    s.appendChild(ol);
    return s;
  }

  // ---------- learn: Lean in a minute ----------
  function learnSection() {
    var s = el('section', { class: 'lp-sec', id: 'learn' });
    s.appendChild(el('h2', { text: 'Lean in a minute' }));
    s.appendChild(para('Lean checks a formal proof against a precise statement. Reviewers still need to decide whether the definitions and assumptions express the intended mathematics.'));
    s.appendChild(el('div', { class: 'lp-learn' }, [
      el('div', { html: '<h3>1. Say what the words mean</h3><code>def</code> and <code>structure</code> lines define the objects: chips on a line, a matrix, a graph. Lean does not know what a “sorted arrangement” is until you tell it.' }),
      el('div', { html: '<h3>2. State the claim</h3>A <code>theorem</code> names a statement. Its parameters may include mathematical objects and assumptions. Reading the statement is the most important check a person can do.' }),
      el('div', { html: '<h3>3. Prove it, step by step</h3>After <code>:= by</code> come tactics. Each one changes the <b>goal</b>, what is still left to prove, until no goal is left.' }),
      el('div', { html: '<h3>4. Check dependencies</h3>A successful build can include placeholders. Use <code>#print axioms</code> to check for <code>sorryAx</code> and other dependencies, then read the theorem’s premises.' })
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

  // Route only to files in the manifest. A shared :L<number> opens the
  // declaration containing that line without playing the intervening code.
  function route() {
    var hash;
    try { hash = decodeURIComponent(location.hash.slice(1)); } catch (_) { hash = ''; }
    var slug = hash.split('/')[0], pos = hash.indexOf('/');
    var path = pos < 0 ? '' : hash.slice(pos + 1);
    var line = /:L([1-9]\d*)$/.exec(path);
    return { slug: slug, path: line ? path.slice(0, -line[0].length) : path, line: line ? Number(line[1]) - 1 : null };
  }
  function loadSelection(p) {
    var r = route(), t = TOURS[p.slug] || {};
    var f = files.find(function (file) { return file.path === r.path; });
    var invalid = r.path && (!f || (r.line != null && (!f.lines || r.line >= f.lines)));
    var fallback = document.getElementById('lp-fallback');
    fallback.hidden = !invalid;
    if (invalid) fallback.textContent = 'That file or line is unavailable in this revision. Showing the starting declaration instead.';
    if (f && !invalid && r.line != null) { openFile(f.path, r.line, true); return; }
    var start = f && !invalid ? f.path : p.headline;
    viewer.open(p, start, start === p.headline ? t.start : null).then(markCurrent);
  }
  function appendReference(p) {
    var evidence = el('div', { id: 'verification-evidence' });
    main.appendChild(evidence);
    main.appendChild(checkSection(p));
    main.appendChild(learnSection());
    main.appendChild(foot());
    if (window.renderLeanEvidence) window.renderLeanEvidence(evidence, p);
    else evidence.appendChild(para('The verification record is unavailable. <a href="' + esc(p.browse) + '">Inspect the source for this revision</a>.'));
  }
  function scrollToSection(id) {
    var t = document.getElementById(id);
    if (!t) return false;
    t.setAttribute('tabindex', '-1');
    t.focus({ preventScroll: true });
    t.scrollIntoView({ behavior: motion.matches ? 'auto' : 'smooth', block: 'start' });
    return true;
  }
  function render() {
    var r = route();
    if (['check', 'learn', 'projects', 'verification-evidence', 'lp-main'].includes(r.slug) && scrollToSection(r.slug)) return;
    var p = Object.prototype.hasOwnProperty.call(bySlug, r.slug) ? bySlug[r.slug] : null;
    if (viewer) viewer.stop();
    viewer = files = null;
    current = p;
    main.textContent = '';
    document.title = (p ? p.id + ' · Lean project' : 'Lean projects') + ' · Combinatorics Library';
    if (!p) {
      main.appendChild(el('header', { class: 'lp-hero' }, [
        el('h1', { text: 'Lean projects' }),
        el('p', { html: 'Explore annotated proofs, check their assumptions and reproduce a build from a pinned revision. Each status describes the scope recorded for that project. <a href="#learn">New to Lean?</a>' })
      ]));
      main.appendChild(grid());
      main.appendChild(learnSection());
      main.appendChild(foot());
      if (!['learn','projects'].includes(r.slug) || !scrollToSection(r.slug)) window.scrollTo(0, 0);
      return;
    }
    var pick = el('select', { id: 'lp-select', onchange: function () { location.hash = pick.value; } },
      CAT.map(function (x) { return el('option', { value: x.slug, text: x.id + ' · ' + x.title, selected: p === x ? '' : null }); }));
    main.appendChild(el('div', { class: 'lp-pick' }, [
      el('a', { href: './', text: '← All Lean projects' }),
      el('label', { for: 'lp-select', class: 'sr', text: 'Choose a project' }), pick
    ]));
    main.appendChild(card(p));
    if(p.status==='external' && !linkOnly(p)) main.appendChild(ghLink('/rights/#'+p.slug+'-code','Source licence and credits','lp-btn alt'));
    window.scrollTo(0, 0);
    if (linkOnly(p)) {main.appendChild(foot());return;}
    if (p.status === 'external' && !p.headline) {
      appendReference(p);
      return;
    }
    var body = el('div', { class: 'lp-body' });
    var vhost = el('div', { id: 'lp-viewer' });
    main.appendChild(el('p', { class: 'lp-cue', html: 'Press <b>Play</b> to follow the source or <b>Show all</b> to read the file. The viewer illustrates proof steps without running Lean.' }));
    main.appendChild(el('p', { id: 'lp-fallback', hidden: true, role: 'status' }));
    main.appendChild(body);
    body.appendChild(el('div', { class: 'lp-files-holder' }));
    body.appendChild(vhost);
    var instance = viewer = new LV.Viewer(vhost, { root: '', assets: '../assets/lean/' });
    appendReference(p);
    fetch('../assets/lean/projects/' + p.slug + '.json?v=' + p.commit.slice(0, 12)).then(function (res) {
      if (!res.ok) throw new Error('Missing manifest');
      return res.json();
    }).then(function (d) {
      if (instance !== viewer) return;
      if (p.archiveDigest) p.entries = new Map(d.files.map(f=>[f.path,f]));
      files = p.status === 'external' ? d.files : [{ path: 'README.md', readme: true }].concat(d.files);
      body.replaceChild(fileList(p, files), body.firstChild);
      loadSelection(p);
    }).catch(function () {
      if (instance !== viewer) return;
      body.replaceChildren(el('p', { class: 'lp-error' }, ['The project files could not be loaded. ', ghLink(p.browse, 'Read the pinned source on GitHub ↗')]));
    });
  }
  function foot() {
    return el('footer', { class: 'lp-foot' }, [
      para('The viewer uses source snapshots from the linked repositories. The annotations are editorial explanations. <a href="../problems/">Catalogue</a> · <a href="../#guide">Library guide</a> · <a href="https://github.com/SimonRJ/SimonRJ.github.io/issues">Report an error</a>')
    ]);
  }
  // Keep the selected source and line in the address bar when navigating to a section.
  document.addEventListener('click', function (ev) {
    if (ev.ctrlKey || ev.metaKey || ev.shiftKey || ev.altKey || ev.defaultPrevented) return;
    var a = ev.target.closest && ev.target.closest('a[href="#check"],a[href="#learn"],a[href="#projects"],a[href="#verification-evidence"],a[href="#lp-main"]');
    if (a && scrollToSection(a.hash.slice(1))) ev.preventDefault();
  });
  window.addEventListener('hashchange', function () {
    if (current && viewer && route().slug === current.slug) { if (files) loadSelection(current); return; }
    render();
  });
  render();
})();
