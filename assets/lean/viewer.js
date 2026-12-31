// Lean viewer: shows the real Lean files of a project being typed out step
// by step, with a plain-words explanation of each step beside the code.
// Data: assets/lean/catalog.js (projects), assets/lean/projects/<slug>.json
// (file lists), assets/lean/guide.js (glossary and tours) and, where Lean's
// goals were recorded, assets/lean/goals/<slug>.json.
(function () {
  'use strict';
  var CAT = window.LEAN_CATALOG || [];
  var GL = window.LEAN_GLOSSARY || {};
  var TOURS = window.LEAN_TOURS || {};

  // ---------- small helpers ----------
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
  function esc(s) { return String(s).replace(/[&<>"]/g, function (c) { return { '&': '&amp;', '<': '&lt;', '>': '&gt;', '"': '&quot;' }[c]; }); }
  function code(s) { return '<code>' + esc(s) + '</code>'; }
  function kb(n) { return n > 1048576 ? (n / 1048576).toFixed(1) + ' MB' : Math.max(1, Math.round(n / 1024)) + ' KB'; }
  function plural(n, w) { return n.toLocaleString('en-AU') + ' ' + w + (n === 1 ? '' : 's'); }
  var cache = {};
  function getText(url) {
    if (!cache[url]) cache[url] = fetch(url).then(function (r) { if (!r.ok) throw new Error(r.status); return r.text(); });
    return cache[url];
  }
  const packs = new Map();
  async function readSource(project, path, url, assets) {
    if (project.archiveOnly && !window.DecompressionStream) throw Error("Cannot unpack source");
    if (!project.bundle || !window.DecompressionStream) return getText(url);
    if (!packs.has(project.slug)) {
      packs.set(project.slug, fetch(assets+'projects/'+project.slug+'.json.gz?v='+project.commit).then(async response=>{
        if(!response.ok) throw Error(response.status);
        const bytes=new Uint8Array(await response.arrayBuffer());
        const blob=new Blob([bytes]);
        const stream=bytes[0]===31 ? blob.stream().pipeThrough(new DecompressionStream('gzip')) : blob.stream();
        return new Response(stream).json();
      }));
    }
    try {
      const pack=await packs.get(project.slug);
      if(Object.hasOwn(pack,path))return pack[path];
    } catch (_) { packs.delete(project.slug); }
    // Retrieve just the compressed ZIP entry for very large NOTT data modules.
    const entry=project.entries?.get(path);
    if(entry?.range){
      const [start,end]=entry.range;
      const res=await fetch(project.archive,{headers:{Range:'bytes='+start+'-'+end}});
      if(!res.ok)throw Error(res.status);
      const data=await res.blob();
      const part=res.status===206 ? data : data.slice(start,end+1);
      if(part.size!==end-start+1)throw Error('Incomplete archive entry');
      const raw=await new Response(part.stream().pipeThrough(new DecompressionStream('deflate-raw'))).arrayBuffer();
      const hash=new Uint8Array(await crypto.subtle.digest('SHA-256',raw));
      if(Array.from(hash,b=>b.toString(16).padStart(2,'0')).join('')!==entry.sha256)throw Error('Source digest mismatch');
      return new TextDecoder().decode(raw);
    }
    if (project.archiveOnly) throw Error("Missing bundled source");
    return getText(url);
  }
  function getJSON(url) { return getText(url).then(JSON.parse); }
  var reduceMotion = window.matchMedia && window.matchMedia('(prefers-reduced-motion: reduce)').matches;

  // ---------- syntax colouring ----------
  var KW = {};
  ('theorem lemma def abbrev structure inductive class instance namespace section end open variable import module public private ' +
   'protected noncomputable by fun let have show match with if then else where example set_option at from do return deriving mutual ' +
   'termination_by decreasing_by universe attribute macro syntax notation calc in Type Prop Sort partial unsafe opaque axiom scoped local ' +
   'extends using only').split(' ').forEach(function (w) { KW[w] = 1; });
  var TAC = {};
  Object.keys(GL).forEach(function (w) { if (GL[w].kind === 'tactic') TAC[w] = 1; });
  var WORD = /[A-Za-z_\u00C0-\u024F\u0370-\u03FF\u1D00-\u1DBF\u2070-\u209F\u2100-\u214F][\w'\u00C0-\u024F\u0370-\u03FF\u1D00-\u1DBF\u2070-\u209F\u2100-\u214F!?]*/y;
  function tokenize(line, st) {
    var out = [], i = 0, n = line.length, m;
    function push(c, t) { if (t) out.push({ c: c, t: t }); }
    while (i < n) {
      if (st.depth > 0) {
        var j = i, d = st.depth;
        while (j < n && d > 0) {
          if (line.startsWith('/-', j)) { d++; j += 2; }
          else if (line.startsWith('-/', j)) { d--; j += 2; }
          else j++;
        }
        push(st.doc ? 'cm doc' : 'cm', line.slice(i, j));
        st.depth = d; if (!d) st.doc = false;
        i = j; continue;
      }
      var ch = line[i];
      if (line.startsWith('--', i)) { push('cm', line.slice(i)); break; }
      if (line.startsWith('/-', i)) { st.depth = 1; st.doc = line[i + 2] === '-' || line[i + 2] === '!'; push(st.doc ? 'cm doc' : 'cm', line.slice(i, i + 2)); i += 2; continue; }
      if (ch === '"') { var k = i + 1; while (k < n && line[k] !== '"') k += line[k] === '\\' ? 2 : 1; push('str', line.slice(i, k + 1)); i = k + 1; continue; }
      if (/\s/.test(ch)) { var s = i; while (i < n && /\s/.test(line[i])) i++; push('', line.slice(s, i)); continue; }
      if (/[0-9]/.test(ch)) { var t0 = i; while (i < n && /[0-9.]/.test(line[i])) i++; push('num', line.slice(t0, i)); continue; }
      if (ch === '#' && /[a-z]/.test(line[i + 1] || '')) { WORD.lastIndex = i + 1; m = WORD.exec(line); push('kw', '#' + m[0]); i += 1 + m[0].length; continue; }
      if (ch === '@' && line[i + 1] === '[') { var e = line.indexOf(']', i); e = e < 0 ? n : e + 1; push('attr', line.slice(i, e)); i = e; continue; }
      WORD.lastIndex = i; m = WORD.exec(line);
      if (m && m.index === i) {
        var w = m[0];
        var c = KW[w] ? 'kw' : TAC[w] ? 'tac' : /^[A-Z]/.test(w) || /^[ℕℤℚℝℂ]/.test(w) ? 'ty' : 'id';
        push(c, w); i += w.length; continue;
      }
      push('sym', ch); i++;
    }
    return out;
  }

  // ---------- splitting a file into steps ----------
  var START = /^(?:\/-|@\[|--|(?:private|protected|noncomputable|public|partial|unsafe|scoped|local|nonrec)\b|(?:theorem|lemma|def|abbrev|structure|inductive|class|instance|example|axiom|opaque|namespace|section|end|open|variable|universe|import|module|set_option|attribute|macro|macro_rules|syntax|notation|infix|infixl|infixr|prefix|postfix|elab|mutual|deriving|#\w+)\b)/;
  var DECL = /^\s*(?:@\[[^\]]*\]\s*)?(?:(?:private|protected|noncomputable|public|partial|unsafe|nonrec)\s+)*(theorem|lemma|def|abbrev|structure|inductive|class|instance|example|axiom|opaque)\b\s*([^\s:({\[⦃]*)/;
  function headKind(l) {
    var t = l.trim();
    if (/^\/-!/.test(t)) return 'moddoc';
    if (/^\/--/.test(t)) return 'doc';
    if (/^\/-/.test(t)) return 'comment';
    if (/^--/.test(t)) return 'linecomment';
    if (/^(?:public\s+)?import\b/.test(t)) return 'import';
    if (/^module\b/.test(t)) return 'module';
    if (/^@\[expose\]\s*public section/.test(t) || /^public section/.test(t)) return 'expose';
    if (/^set_option\b/.test(t)) return 'option';
    if (/^#print\s+axioms/.test(t)) return 'axioms';
    if (/^#/.test(t)) return 'command';
    if (/^open\b/.test(t)) return 'open';
    if (/^namespace\b/.test(t)) return 'namespace';
    if (/^(?:noncomputable\s+)?section\b/.test(t)) return 'section';
    if (/^end\b/.test(t)) return 'end';
    if (/^variable\b/.test(t)) return 'variable';
    if (/^universe\b/.test(t)) return 'universe';
    if (DECL.test(l)) return 'decl';
    return 'other';
  }
  var GROUP = { import: 1, option: 1, axioms: 1, command: 1, open: 1, variable: 1 };
  function splitBlocks(lines) {
    var starts = [], depth = 0;
    for (var i = 0; i < lines.length; i++) {
      var l = lines[i];
      if (depth === 0 && l.length && !/^\s/.test(l) && START.test(l)) starts.push(i);
      // track block comments so a comment's own lines never start a block
      var st = { depth: depth, doc: false };
      tokenize(l, st);
      depth = st.depth;
    }
    if (!starts.length || starts[0] !== 0) starts.unshift(0);
    var raw = [];
    for (var k = 0; k < starts.length; k++) raw.push({ a: starts[k], b: (k + 1 < starts.length ? starts[k + 1] : lines.length) - 1, kind: headKind(lines[starts[k]]) });
    // merge: doc comments and line comments go with what follows; group repeated one-liners
    var out = [];
    for (var r = 0; r < raw.length; r++) {
      var bl = raw[r], prev = out[out.length - 1];
      if (prev && (prev.kind === 'doc' || (prev.kind === 'linecomment' && !/^\s*$/.test(lines[bl.a - 1] || 'x')))) {
        prev.b = bl.b; prev.doc = prev.doc || lines.slice(prev.a, bl.a).join('\n'); prev.kind = bl.kind; prev.head = bl.a; continue;
      }
      if (prev && GROUP[bl.kind] && prev.kind === bl.kind) { prev.b = bl.b; continue; }
      if (prev && bl.kind === 'expose' && prev.kind === 'module') { prev.b = bl.b; continue; }
      bl.head = bl.a;
      out.push(bl);
    }
    // trim trailing blank lines from each block for display (they stay in the file)
    out.forEach(function (b) {
      b.end = b.b; while (b.end > b.a && /^\s*$/.test(lines[b.end])) b.end--;
      if (b.kind === 'decl') { var m = DECL.exec(lines[b.head]); if (m) { b.declKind = m[1]; b.name = m[2] || ''; } }
    });
    return out.filter(function (b) { return lines.slice(b.a, b.end + 1).join('').trim(); });
  }

  // ---------- plain-words explanations ----------
  function docText(doc) {
    if (!doc) return '';
    return doc.replace(/^\s*\/--?!?/, '').replace(/-\/\s*$/, '').replace(/^\s*--\s?/gm, '').trim();
  }
  function findTactics(txt) {
    var seen = {}, list = [];
    txt.replace(WORD_G(), function (w) { if (TAC[w] && !seen[w]) { seen[w] = 1; list.push(w); } return w; });
    return list;
  }
  function WORD_G() { return new RegExp(WORD.source, 'g'); }
  var KIND_WORDS = { theorem: 'theorem', lemma: 'lemma', def: 'definition', abbrev: 'short name', structure: 'structure', inductive: 'new type', class: 'class', instance: 'instance', example: 'example', axiom: 'axiom', opaque: 'opaque definition' };
  function autoExplain(b, lines, proj) {
    var body = lines.slice(b.a, b.end + 1).join('\n');
    var head = lines[b.head] || '';
    var t = '', title = '';
    switch (b.kind) {
      case 'module': title = 'Module header'; t = 'This line uses Lean’s newer module system, which decides which definitions other files may see. It does not change any mathematics.'; break;
      case 'expose': title = 'Make the definitions visible'; t = 'Lets files that import this one see everything defined below. It does not change any mathematics.'; break;
      case 'import':
        var imps = (body.match(/import\s+([\w.]+)/g) || []).map(function (s) { return s.replace(/import\s+/, ''); });
        var ml = imps.filter(function (s) { return /^Mathlib/.test(s); }), own = imps.filter(function (s) { return !/^(Mathlib|Lean|Std|Init)\b/.test(s); });
        title = 'Load what this file builds on';
        t = 'Each <code>import</code> loads another file, so its definitions and results can be used here.';
        if (ml.length) t += ' ' + plural(ml.length, 'import') + ' come from <b>Mathlib</b>, the big shared library of mathematics that thousands of people have written and checked in Lean.';
        if (own.length) t += ' ' + plural(own.length, 'import') + ' ' + (own.length === 1 ? 'is a file' : 'are files') + ' from this project: ' + own.slice(0, 6).map(code).join(', ') + (own.length > 6 ? ' and more' : '') + '.';
        if (imps.some(function (s) { return /^(Std|Lean)\b/.test(s); })) t += ' <code>Std</code> and <code>Lean</code> come with Lean itself.';
        break;
      case 'moddoc': title = 'Notes for human readers'; t = 'A comment block written by the author to explain what this file is about. Lean skips it, so it cannot affect the proof.'; break;
      case 'comment': case 'linecomment': title = 'A comment'; t = 'Notes for people reading the file. Lean ignores comments completely.'; break;
      case 'namespace': title = 'Start a namespace'; t = 'From here on, names belong to the family ' + code(head.replace(/^\s*namespace\s+/, '').trim()) + '. A result called <code>foo</code> here is really <code>' + esc(head.replace(/^\s*namespace\s+/, '').trim()) + '.foo</code>.'; break;
      case 'section': title = 'Start a section'; t = 'Opens a section, a way of grouping the results that follow. ' + (/noncomputable/.test(head) ? '<code>noncomputable</code> means some definitions describe objects a computer cannot simply calculate, such as real numbers.' : ''); break;
      case 'end': title = 'Close it'; t = 'Closes the namespace or section opened earlier' + (head.replace(/^\s*end\s*/, '').trim() ? ' (' + code(head.replace(/^\s*end\s*/, '').trim()) + ')' : '') + '.'; break;
      case 'open': title = 'Use short names'; t = 'Lets the file write short names from these families instead of their long full names. It only saves typing.'; break;
      case 'variable': title = 'Names used below'; t = '<code>variable</code> sets up names such as ' + code((body.match(/[({]\s*([^:)]+):/) || [, 'n'])[1].trim()) + ' that the results below can use, so they need not be repeated each time.'; break;
      case 'universe': title = 'Universe levels'; t = 'A technical setting about sizes of types. It does not change the mathematics.'; break;
      case 'option':
        title = 'A setting';
        t = 'Changes how Lean works, never what is true.';
        if (/maxHeartbeats/.test(body)) t += ' <code>maxHeartbeats</code> gives Lean more time before it gives up on a long calculation.';
        if (/maxRecDepth/.test(body)) t += ' <code>maxRecDepth</code> lets it go deeper into long chains of computation.';
        break;
      case 'axioms':
        title = 'Check which axioms are used';
        t = '<code>#print axioms</code> asks Lean which basic assumptions a result depends on. For a finished proof the answer should be only <code>propext</code>, <code>Classical.choice</code> and <code>Quot.sound</code>, the standard foundations used throughout Lean’s mathematics. If a step were missing (<code>sorry</code>) the list would include <code>sorryAx</code>, and an unproved assumption added with <code>axiom</code> would show up by name.';
        break;
      case 'command': title = 'Ask Lean a question'; t = 'A command starting with # asks Lean to show something, such as the exact statement of a result (<code>#check</code>). It does not add anything to the proof.'; break;
      case 'decl':
        var k = b.declKind, nm = b.name;
        title = (KIND_WORDS[k] || k) + (nm ? ' ' + nm : '');
        title = title.charAt(0).toUpperCase() + title.slice(1);
        if (k === 'theorem' || k === 'lemma') {
          var byTac = /:=\s*by\b/.test(body) || /^\s*by\b/m.test(body);
          t = 'States a result called ' + code(nm) + ' and proves it. Everything before <code>:=</code> is the claim, with its assumptions in brackets; everything after is the proof, which Lean checks completely.';
          t += byTac ? ' The proof is written with <b>tactics</b>, step-by-step instructions that change what is left to prove until nothing is left.' : ' The proof is written as a direct expression that Lean checks has the right type.';
          if (/decide\s*\+kernel/.test(body)) t += ' <code>decide +kernel</code> means Lean’s small trusted core checks a finite calculation itself.';
        } else if (k === 'def' || k === 'abbrev') {
          t = 'Defines ' + code(nm) + ', a new word the results can use. A definition makes no claim, so there is nothing to prove; it only says what the word means.';
        } else if (k === 'structure') {
          var fields = (body.match(/^\s{2,}(\w+)\s*:/gm) || []).map(function (s) { return s.trim().replace(/\s*:$/, ''); });
          t = 'A <code>structure</code> is a record with named parts' + (fields.length ? ': ' + fields.slice(0, 8).map(code).join(', ') : '') + '. When a theorem takes one as an assumption, every part must be supplied.';
          if (/:\s*Prop\b/.test(head)) t += ' Because it ends in <code>Prop</code>, it is a list of statements, not of data.';
        } else if (k === 'inductive') {
          var cons = (body.match(/^\s*\|\s*(\w+)/gm) || []).map(function (s) { return s.replace(/[\s|]/g, ''); });
          t = 'Defines a new kind of object by listing every way to build one' + (cons.length ? ': ' + cons.slice(0, 8).map(code).join(', ') : '') + '.';
        } else if (k === 'instance' || k === 'class') {
          t = 'Tells Lean a standard fact it can find automatically later, so it does not have to be repeated.';
        } else if (k === 'axiom') {
          t = '<b>An axiom is assumed without proof.</b> Anything that uses it depends on it, and <code>#print axioms</code> would list it.';
        } else {
          t = 'Part of the project’s setup.';
        }
        break;
      default: title = 'More of the file'; t = 'More Lean code.';
    }
    return { title: title, text: t };
  }

  // ---------- the viewer ----------
  function Viewer(host, opts) {
    this.host = host;
    this.o = opts || {};
    this.root = this.o.root || '';
    this.assets = this.o.assets || '../assets/lean/';
    this.speed = 1;
    this.build();
  }
  Viewer.prototype.build = function () {
    var self = this;
    var h = this.host;
    h.classList.add('lv');
    if (this.o.embed) h.classList.add('lv-embed');
    // editor
    this.tabName = el('span', { class: 'lv-tab' });
    this.source = el('a', { class: 'lv-source', text: 'Source ↗', target: '_blank', rel: 'noopener', hidden: true });
    this.stepLabel = el('span', { class: 'lv-steplabel', 'aria-live': 'polite' });
    this.btnPrev = el('button', { type: 'button', class: 'lv-btn', 'aria-label': 'Previous step', onclick: function () { self.go(self.step - 1); } }, [el('span', { 'aria-hidden': 'true', text: '‹' })]);
    this.btnPlay = el('button', { type: 'button', class: 'lv-btn lv-play', onclick: function () { self.toggle(); } });
    this.btnNext = el('button', { type: 'button', class: 'lv-btn', 'aria-label': 'Next step', onclick: function () { self.go(self.step + 1); } }, [el('span', { 'aria-hidden': 'true', text: '›' })]);
    this.btnSpeed = el('button', { type: 'button', class: 'lv-btn lv-speed', title: 'Typing speed', onclick: function () { self.speed = self.speed === 1 ? 2 : self.speed === 2 ? 4 : 1; self.btnSpeed.textContent = self.speed + '×'; } }, ['1×']);
    // The Lean page offers the whole screen. Escape or the same button brings the page back.
    this.btnFull = this.o.full ? el('button', { type: 'button', class: 'lv-btn lv-fullbtn', 'aria-pressed': 'false', onclick: function () { self.fill(!h.classList.contains('lv-full')); } }, ['Full screen']) : null;
    if (this.o.full) document.addEventListener('keydown', function (ev) { if (ev.key === 'Escape' && h.classList.contains('lv-full')) self.fill(false); });
    this.btnAll = el('button', { type: 'button', class: 'lv-btn lv-all', onclick: function () { self.showAll(); } }, ['Show all']);
    this.jump = el('select', { class: 'lv-jump', 'aria-label': 'Jump to a step', onchange: function () { self.go(+self.jump.value); } });
    this.bar = el('div', { class: 'lv-bar', 'aria-hidden': 'true' }, [el('span')]);
    this.codeBox = el('div', { class: 'lv-code', tabindex: '0', 'aria-label': 'Lean code' });
    this.startBtn = el('button', { type: 'button', class: 'lv-start', onclick: function () { self.overlay.hidden = true; self.play(); } }, [el('span', { class: 'lv-start-ico', 'aria-hidden': 'true', text: '▶' }), el('span', { text: 'Watch it being built' })]);
    this.fromTop = el('button', { type: 'button', class: 'lv-fromtop', onclick: function () { self.overlay.hidden = true; self.lineEls.forEach(function (d) { d.classList.add('pending'); }); self.revealed = -1; self.select(0, true, true); self.play(); } }, ['or start from line 1']);
    this.overlay = el('div', { class: 'lv-overlay' }, [this.startBtn, this.fromTop]);
    var editor = el('div', { class: 'lv-editor' }, [
      el('div', { class: 'lv-chrome' }, [el('span', { class: 'lv-dots', 'aria-hidden': 'true' }, [el('i'), el('i'), el('i')]), this.tabName, this.source]),
      el('div', { class: 'lv-controls' }, [this.btnPrev, this.btnPlay, this.btnNext, this.stepLabel, el('span', { class: 'lv-grow' }), this.btnSpeed, this.btnAll, this.btnFull]),
      this.bar,
      el('div', { class: 'lv-codewrap' }, [this.codeBox, this.overlay])
    ]);
    // explanation
    this.exTitle = el('h3', { class: 'lv-ex-title' });
    this.exMeta = el('p', { class: 'lv-ex-meta' });
    this.exText = el('div', { class: 'lv-ex-text' });
    this.exDoc = el('blockquote', { class: 'lv-ex-doc', hidden: '' });
    this.goalBox = el('div', { class: 'lv-goals', hidden: '' });
    this.words = el('div', { class: 'lv-words' });
    this.tapped = el('div', { class: 'lv-tapped', hidden: '', 'aria-live': 'polite' });
    var explain = el('aside', { class: 'lv-explain', 'aria-label': 'What is happening' }, [
      el('p', { class: 'lv-ex-kicker', text: 'What’s happening' }), this.exMeta, this.exTitle, this.exText, this.exDoc, this.goalBox, this.tapped, this.words
    ]);
    if (!this.o.embed) {
      this.jumpWrap = el('label', { class: 'lv-jumpwrap' }, [el('span', { text: 'Jump to' }), this.jump]);
      explain.insertBefore(this.jumpWrap, explain.firstChild);
    }
    this.work = el('div', { class: 'lv-work' }, [editor, explain]);
    h.appendChild(this.work);
    this.setPlayLabel(false);
    this.enableControls(false);
    this.codeBox.addEventListener('click', function (ev) {
      var tok = ev.target.closest('[data-w]');
      if (tok) self.showWord(tok.getAttribute('data-w'));
      var line = ev.target.closest('.cl');
      if (line && !line.classList.contains('pending')) {
        var n = +line.getAttribute('data-n');
        for (var s = 0; s < self.steps.length; s++) if (n >= self.steps[s].a && n <= self.steps[s].b) { if (s !== self.step) { self.stop(); self.select(s, true); } break; }
      }
    });
    this.codeBox.addEventListener('keydown', function (ev) {
      if (ev.key === 'ArrowRight') { self.go(self.step + 1); ev.preventDefault(); }
      if (ev.key === 'ArrowLeft') { self.go(self.step - 1); ev.preventDefault(); }
    });
  };
  Viewer.prototype.fill = function (on) {
    this.host.classList.toggle('lv-full', on);
    document.documentElement.classList.toggle('lv-lock', on);
    this.btnFull.textContent = on ? 'Close' : 'Full screen';
    this.btnFull.setAttribute('aria-pressed', String(on));
    if (this.steps && this.steps[this.step]) this.scrollToLine(this.steps[this.step].a, true);
    if (!on) this.host.scrollIntoView({ block: 'nearest' });
  };
  Viewer.prototype.enableControls = function (enabled) {
    [this.btnPrev, this.btnPlay, this.btnNext, this.btnAll, this.jump].forEach(function (b) { b.disabled = !enabled; });
  };
  Viewer.prototype.setPlayLabel = function (on) {
    this.btnPlay.textContent = on ? '❚❚ Pause' : (this.done ? '↻ Replay' : '▶ Play');
    this.btnPlay.setAttribute('aria-label', on ? 'Pause' : this.done ? 'Replay' : 'Play');
  };

  // Load a file of a project. proj is a catalog entry; path a file path.
  Viewer.prototype.open = function (proj, path, focusLine) {
    var self = this;
    this.stop();
    this.proj = proj; this.path = path;
    var request = this.request = {};
    this.steps = null;
    this.done = false;
    this.setPlayLabel(false);
    this.enableControls(false);
    this.source.hidden = true;
    this.stepLabel.textContent = '';
    this.bar.firstChild.style.width = '0%';
    this.jump.textContent = '';
    this.exTitle.textContent = '';
    this.exMeta.textContent = '';
    this.exText.textContent = '';
    this.words.textContent = '';
    this.exDoc.hidden = this.goalBox.hidden = this.tapped.hidden = true;
    this.tabName.textContent = path.split('/').pop();
    this.tabName.title = path;
    this.codeBox.textContent = '';
    this.codeBox.appendChild(el('p', { class: 'lv-loading', text: 'Loading ' + path + '…' }));
    this.overlay.hidden = true;
    var url = this.root + proj.base + (path === 'GUIDE.md' && proj.notes || path) + '?v=' + proj.commit.slice(0, 12);
    var goalsP = proj.goals ? getJSON(this.assets + 'goals/' + proj.goals + '.json').catch(function () { return null; }) : Promise.resolve(null);
    return Promise.all([readSource(proj,path,url,this.assets), goalsP]).then(function (r) {
      if (self.request !== request) return;
      self.load(r[0], r[1] && r[1].files ? r[1].files[path] : null, focusLine);
    }, function () {
      if (self.request !== request) return;
      self.codeBox.textContent = '';
      self.codeBox.appendChild(el('p', { class: 'lv-loading' }, ['This file could not be loaded. ', el('a', { href: proj.archiveOnly ? proj.archive : proj.browse + '/' + path, target: '_blank', rel: 'noopener', text: proj.archiveOnly ? 'Download the archive' : 'Open it on GitHub' }), '.']));
    });
  };
  Viewer.prototype.load = function (text, goals, focusLine) {
    var self = this;
    text = text.replace(/\r\n?/g, '\n');
    if (text.endsWith('\n')) text = text.slice(0, -1);
    var lines = this.lines = text.split('\n');
    var isLean = /\.lean$/.test(this.path);
    // colour every line once
    var st = { depth: 0, doc: false };
    this.toks = lines.map(function (l) { return isLean && l.length<16000 ? tokenize(l, st) : [{ c: '', t: l }]; });
    this.codeBox.textContent = '';
    var frag = document.createDocumentFragment();
    this.lineEls = lines.map(function (l, i) {
      var tx = el('span', { class: 'tx' });
      tx.style.setProperty('--ind', String(l.replace(/\t/g, '  ').match(/^ */)[0].length));
      self.toks[i].forEach(function (tk) { tx.appendChild(self.tokEl(tk)); });
      var d = el('div', { class: 'cl pending', 'data-n': String(i) }, [el('span', { class: 'no', 'aria-hidden': 'true', text: String(i + 1) }), tx]);
      frag.appendChild(d);
      return d;
    });
    this.codeBox.appendChild(frag);
    // steps
    var tour = TOURS[this.proj.slug] || {};
    this.goals = goals || [];
    this.steps = [];
    if (!isLean) {
      this.steps.push({ a: 0, b: lines.length - 1, title: 'The project’s notes', text: 'This is the project’s guide: notes written by its author for people, explaining what is proved and how to check it. Lean does not read this file.' });
    } else {
      splitBlocks(lines).forEach(function (b) { self.addSteps(b, tour); });
    }
    this.jump.textContent = '';
    this.steps.forEach(function (s, i) { self.jump.appendChild(el('option', { value: String(i), text: (i + 1) + '. ' + s.title + ' (line ' + (s.a + 1) + ')' })); });
    this.step = -1;
    this.revealed = -1;
    this.done = false;
    var target = 0;
    if (typeof focusLine === 'string') {
      for (var q = 0; q < this.steps.length; q++) if (this.steps[q].name && this.steps[q].name.split('.').pop() === focusLine) { target = q; break; }
    } else if (focusLine != null) {
      for (var s = 0; s < this.steps.length; s++) if (focusLine >= this.steps[s].a && focusLine <= this.steps[s].b) { target = s; break; }
    }
    if (!this.steps.length) {
      this.codeBox.textContent = 'This file contains no proof steps.';
      return;
    }
    this.enableControls(true);
    this.target = target;
    this.overlay.hidden = false;
    this.startBtn.lastChild.textContent = target ? 'Play from this theorem' : 'Play from the start';
    this.fromTop.hidden = !target;
    this.noGoalNoted = false;
    this.select(target, true, true);
    if (target) this.revealTo(target - 1);
    this.updateBar();
    this.setPlayLabel(false);
    this.codeBox.scrollTop = 0;
    if (target) this.scrollToLine(this.steps[target].a, true);
    if (this.o.autoplay) { this.overlay.hidden = true; this.play(); }
  };
  Viewer.prototype.tokEl = function (tk) {
    var c = tk.c, t = tk.t;
    if (!c) return document.createTextNode(t);
    var attrs = { class: 't-' + c.split(' ').join(' t-') };
    if ((c === 'tac' || c === 'kw' || c === 'ty' || c === 'sym') && GL[t]) attrs['data-w'] = t;
    if (c === 'kw' && t === '#print') attrs['data-w'] = '#print';
    var s = el('span', attrs);
    s.textContent = t;
    return s;
  };
  // Turn one block into one or more steps.
  Viewer.prototype.addSteps = function (b, tour) {
    var self = this, lines = this.lines;
    var note = b.kind === 'decl' && tour.notes ? tour.notes[b.name] || tour.notes[(b.name || '').split('.').pop()] : null;
    var auto = autoExplain(b, lines, this.proj);
    var doc = docText(b.doc);
    var title = note && note.title ? note.title : auto.title;
    var base = note && note.text ? note.text : auto.text;
    var inGoals = this.goals.filter(function (g) { return g.line - 1 >= b.a && g.line - 1 <= b.end; });
    var cuts = [];
    if (note && note.parts) {
      var from = b.head;
      note.parts.forEach(function (p) {
        for (var i = from; i <= b.end; i++) if (lines[i].indexOf(p.at) >= 0) { cuts.push({ line: i, text: p.text }); from = i + 1; break; }
      });
    }
    inGoals.forEach(function (g) { if (!cuts.some(function (c) { return c.line === g.line - 1; })) cuts.push({ line: g.line - 1 }); });
    cuts.sort(function (x, y) { return x.line - y.line; });
    if (!cuts.length || (cuts.length === 1 && cuts[0].line <= b.a)) {
      this.steps.push({ a: b.a, b: b.end, title: title, text: cuts[0] && cuts[0].text ? cuts[0].text : base, doc: doc, name: b.name, tactics: findTactics(lines.slice(b.a, b.end + 1).join('\n')),
        goal: inGoals[0] || null, kind: b.kind });
      return;
    }
    if (cuts[0].line === b.head && b.head > b.a) cuts[0].line = b.a;
    if (cuts[0].line > b.a) cuts.unshift({ line: b.a, text: base });
    else if (!cuts[0].text) cuts[0].text = base;
    var lastText = base;
    cuts.forEach(function (c, i) {
      var a = i === 0 ? b.a : c.line, e = i + 1 < cuts.length ? cuts[i + 1].line - 1 : b.end;
      var g = inGoals.filter(function (x) { return x.line - 1 === c.line; })[0] || null;
      var txt = c.text || (g ? self.goalText(g) : lastText);
      if (c.text) lastText = c.text;
      self.steps.push({ a: a, b: e, title: title + (cuts.length > 1 ? ' · part ' + (i + 1) + ' of ' + cuts.length : ''), text: txt, doc: i === 0 ? doc : '', name: b.name,
        tactics: findTactics(lines.slice(a, e + 1).join('\n')), goal: g, kind: b.kind });
    });
  };
  Viewer.prototype.goalText = function (g) {
    var w = g.tactic, gl = GL[w] || GL[(w || '').replace(/Seq$|_$/, '')];
    var line = this.lines[g.line - 1].trim().split(/\s/)[0];
    var e = GL[line];
    return e ? 'This step uses ' + code(line) + ': ' + e.text : 'One step of the proof. Watch how Lean’s goal changes below.';
  };

  // ---------- showing a step ----------
  Viewer.prototype.select = function (i, instant, quiet) {
    if (!this.steps || !this.steps.length) return;
    i = Math.max(0, Math.min(this.steps.length - 1, i));
    var s = this.steps[i];
    var prev = this.steps[this.step];
    if (prev) for (var k = prev.a; k <= prev.b; k++) this.lineEls[k].classList.remove('cur');
    this.step = i;
    for (var j = s.a; j <= s.b; j++) this.lineEls[j].classList.add('cur');
    this.jump.value = String(i);
    this.stepLabel.textContent = 'Step ' + (i + 1) + ' of ' + this.steps.length;
    this.btnPrev.disabled = i === 0;
    this.btnNext.disabled = i === this.steps.length - 1 && this.revealed >= i;
    this.explain(s, instant);
    if (instant && !quiet) { this.revealTo(i); this.scrollToLine(s.a); }
    this.updateBar();
  };
  Viewer.prototype.explain = function (s, instant) {
    if (!this.proj.archiveOnly && this.proj.browse && this.path !== 'README.md' && this.path !== 'GUIDE.md') {
      this.source.href = this.proj.browse.replace('/tree/', '/blob/') + '/' + this.path + '#L' + (s.a + 1) + (s.a === s.b ? '' : '-L' + (s.b + 1));
      this.source.title = 'Open this step on GitHub · ' + (this.proj.release || this.proj.commit.slice(0, 9));
      this.source.hidden = false;
    }
    this.exMeta.textContent = 'Step ' + (this.step + 1) + ' of ' + this.steps.length + ' · ' + (s.a === s.b ? 'line ' + (s.a + 1) : 'lines ' + (s.a + 1) + '–' + (s.b + 1));
    this.exTitle.textContent = s.title;
    this.exText.innerHTML = s.text;
    if (s.doc) { this.exDoc.hidden = false; this.exDoc.textContent = ''; this.exDoc.appendChild(el('b', { text: 'The author’s note says: ' })); this.exDoc.appendChild(document.createTextNode(s.doc.length > 600 ? s.doc.slice(0, 600) + '…' : s.doc)); }
    else this.exDoc.hidden = true;
    this.renderGoals(s, instant);
    this.tapped.hidden = true;
    // words and symbols in this step
    var seen = {}, items = [];
    var txt = this.lines.slice(s.a, s.b + 1).join('\n');
    var stripped = txt.replace(/--.*$/gm, '').replace(/\/-[\s\S]*?-\//g, '');
    (s.tactics || []).forEach(function (w) { if (!seen[w]) { seen[w] = 1; items.push(w); } });
    (stripped.match(WORD_G()) || []).forEach(function (w) { if (GL[w] && GL[w].kind !== 'tactic' && !seen[w] && items.length < 14) { seen[w] = 1; items.push(w); } });
    Object.keys(GL).forEach(function (w) { if (GL[w].kind === 'symbol' && !seen[w] && items.length < 14 && w.length <= 2 && !/[\w]/.test(w) && stripped.indexOf(w) >= 0) { seen[w] = 1; items.push(w); } });
    this.words.textContent = '';
    if (items.length && this.o.wordList !== false) {
      this.words.appendChild(el('p', { class: 'lv-words-h', text: 'Words and symbols in this step' }));
      var dl = el('dl');
      items.slice(0, 8).forEach(function (w) {
        dl.appendChild(el('dt', null, [el('code', { text: w })]));
        dl.appendChild(el('dd', { html: GL[w].text }));
      });
      this.words.appendChild(dl);
      if (items.length > 8) this.words.appendChild(el('p', { class: 'lv-words-more', text: 'Tap any coloured word in the code to see what it means.' }));
    }
  };
  function goalNode(list, label, empty) {
    var box = el('div', { class: 'lv-goal' }, [el('p', { class: 'lv-goal-h', text: label })]);
    if (!list.length) box.appendChild(el('p', { class: 'lv-goal-done', text: empty }));
    list.forEach(function (g, i) {
      var pre = el('pre');
      g.split('\n').forEach(function (ln, k) {
        var isGoal = /^⊢/.test(ln);
        pre.appendChild(el('span', { class: isGoal ? 'g-turn' : 'g-hyp', text: ln }));
        pre.appendChild(document.createTextNode('\n'));
      });
      if (list.length > 1) box.appendChild(el('p', { class: 'lv-goal-n', text: 'Goal ' + (i + 1) + ' of ' + list.length }));
      box.appendChild(pre);
    });
    return box;
  }
  Viewer.prototype.renderGoals = function (s, instant) {
    var gb = this.goalBox;
    gb.textContent = '';
    if (!s.goal) {
      if (this.goals.length && s.kind === 'decl') { gb.hidden = true; return; }
      if (!this.goals.length && s.kind === 'decl' && /theorem|lemma/.test(this.lines[s.a] + this.lines[Math.min(s.b, s.a + 3)]) && !this.o.embed && (!this.noGoalNoted || this.noteStep === this.step)) {
        gb.hidden = false;
        this.noGoalNoted = true; this.noteStep = this.step;
        gb.appendChild(el('p', { class: 'lv-goal-note', html: 'Lean shows what is left to prove after every step when you open this file in VS Code with the Lean extension (see <a href="#check">Check it on your own computer</a>). This page shows those goals only for OPAC-001 and Stanley-22, where they were recorded from a real run of Lean.' }));
        return;
      }
      gb.hidden = true; return;
    }
    gb.hidden = false;
    gb.appendChild(el('p', { class: 'lv-goal-title', html: 'Lean’s view <span>recorded from a real run of Lean ' + esc(this.proj.toolchain.replace(/.*:v?/, '')) + '</span>' }));
    gb.appendChild(goalNode(s.goal.before, 'Before this step: what is left to prove', 'Nothing left to prove.'));
    var after = goalNode(s.goal.after, 'After this step', 'No goals left. This part is proved ✓');
    after.classList.add('lv-after');
    if (!instant) after.classList.add('waiting');
    gb.appendChild(after);
    this.afterEl = after;
    gb.appendChild(el('p', { class: 'lv-goal-key', html: 'Lines above <code>⊢</code> are facts you may use. The line starting <code>⊢</code> is the goal.' }));
  };
  Viewer.prototype.showWord = function (w) {
    var g = GL[w];
    if (!g) return;
    this.tapped.hidden = false;
    this.tapped.innerHTML = '';
    this.tapped.appendChild(el('p', null, [el('b', { text: 'You tapped ' }), el('code', { text: w })]));
    this.tapped.appendChild(el('p', { html: g.text }));
  };
  Viewer.prototype.revealTo = function (i) {
    if (i < 0) return;
    var last = this.steps[i].b;
    for (var k = 0; k <= last; k++) this.lineEls[k].classList.remove('pending');
    // lines between steps (blank lines) too
    var nextA = i + 1 < this.steps.length ? this.steps[i + 1].a - 1 : this.lines.length - 1;
    for (var m = last + 1; m <= nextA; m++) this.lineEls[m].classList.remove('pending');
    this.revealed = Math.max(this.revealed, i);
    if (this.afterEl) this.afterEl.classList.remove('waiting');
    this.updateBar();
  };
  Viewer.prototype.updateBar = function () {
    if (!this.steps) return;
    var f = this.steps.length ? (this.revealed + 1) / this.steps.length : 0;
    this.bar.firstChild.style.width = (f * 100).toFixed(1) + '%';
  };
  Viewer.prototype.scrollToLine = function (n, top) {
    var line = this.lineEls[n], box = this.codeBox;
    if (!line) return;
    if (line.classList.contains('pending')) { box.scrollTop = box.scrollHeight; return; }   // it is typed after the last line shown
    var y = line.offsetTop, h = box.clientHeight;
    if (top || y < box.scrollTop + 8 || y > box.scrollTop + h - 40) box.scrollTop = Math.max(0, y - (top ? 12 : h * 0.35));
  };

  // ---------- typing animation ----------
  Viewer.prototype.typeStep = function (i, done) {
    var self = this, s = this.steps[i];
    var a = s.a, b = Math.min(s.b, this.lines.length - 1);
    var nextA = i + 1 < this.steps.length ? this.steps[i + 1].a - 1 : this.lines.length - 1;
    var total = 0;
    for (var k = a; k <= b; k++) total += this.lines[k].length + 1;
    var lineNo = a, chars = [], pos = 0, caret = el('span', { class: 'lv-caret', 'aria-hidden': 'true' });
    function startLine() {
      var d = self.lineEls[lineNo];
      d.classList.remove('pending');
      var tx = d.querySelector('.tx');
      chars = [];
      Array.prototype.forEach.call(tx.childNodes, function (n) { chars.push({ node: n, text: n.textContent }); n.textContent = ''; });
      pos = 0;
      tx.appendChild(caret);
      self.scrollToLine(lineNo);
    }
    if (reduceMotion) { this.revealTo(i); done(); return; }
    startLine();
    var budget = 0;
    function frame() {
      if (self.typingId !== id) { finishLine(); return; }
      var rate = Math.max(1.6, total / 150) * self.speed;
      budget += rate;
      while (budget >= 1) {
        budget -= 1;
        // add one character
        var item = null, off = pos;
        for (var c = 0; c < chars.length; c++) { if (off < chars[c].text.length) { item = chars[c]; break; } off -= chars[c].text.length; }
        if (!item) {
          finishLine();
          if (lineNo >= b) { for (var m = b + 1; m <= nextA; m++) self.lineEls[m].classList.remove('pending'); self.revealed = Math.max(self.revealed, i); self.updateBar(); done(); return; }
          lineNo++; startLine(); continue;
        }
        item.node.textContent = item.text.slice(0, off + 1);
        item.node.parentNode.insertBefore(caret, item.node.nextSibling);
        pos++;
      }
      self.raf = requestAnimationFrame(frame);
    }
    function finishLine() {
      chars.forEach(function (c) { c.node.textContent = c.text; });
      if (caret.parentNode) caret.parentNode.removeChild(caret);
    }
    // If interrupted, restore the text before the same line can be read again.
    this.restoreLine = finishLine;
    var id = this.typingId = {};
    this.raf = requestAnimationFrame(frame);
  };
  Viewer.prototype.play = function () {
    var self = this;
    if (!this.steps || !this.steps.length) return;
    this.overlay.hidden = true;
    if (this.done) { this.done = false; this.lineEls.forEach(function (d) { d.classList.add('pending'); }); this.revealed = -1; this.select(0, true, true); }
    this.playing = true;
    this.setPlayLabel(true);
    var start = this.revealed >= this.step ? this.step + 1 : this.step;
    if (start >= this.steps.length) { this.finish(); return; }
    // reveal everything before the start instantly
    if (start > 0 && this.revealed < start - 1) this.revealTo(start - 1);
    (function run(i) {
      if (!self.playing) return;
      self.select(i, false);
      self.typeStep(i, function () {
        if (self.afterEl) self.afterEl.classList.remove('waiting');
        self.btnNext.disabled = i === self.steps.length - 1;
        if (!self.playing) return;
        if (i + 1 >= self.steps.length) { self.finish(); return; }
        var wait = (self.steps[i].goal ? 2600 : 1500) / self.speed + Math.min(2500, (self.steps[i].text || '').length * 6) / self.speed;
        self.timer = setTimeout(function () { run(i + 1); }, wait);
      });
    })(start);
  };
  Viewer.prototype.finish = function () {
    this.playing = false; this.done = true; this.setPlayLabel(false);
    if (this.o.onFinish) this.o.onFinish();
  };
  Viewer.prototype.stop = function () {
    this.playing = false;
    clearTimeout(this.timer);
    this.typingId = null;
    if (this.raf) cancelAnimationFrame(this.raf);
    if (this.restoreLine) { this.restoreLine(); this.restoreLine = null; }
    this.setPlayLabel(false);
  };
  Viewer.prototype.toggle = function () { if (this.playing) this.stop(); else this.play(); };
  Viewer.prototype.go = function (i) {
    if (!this.steps || !this.steps.length) return;
    this.stop();
    this.overlay.hidden = true;
    this.done = false;
    i = Math.max(0, Math.min(this.steps.length - 1, i));
    if (i > 0) this.revealTo(i - 1);
    // stepping forward types the next step; stepping back just shows it
    if (i > this.revealed) {
      var self = this;
      this.select(i, false);
      this.typeStep(i, function () { if (self.afterEl) self.afterEl.classList.remove('waiting'); self.btnNext.disabled = i === self.steps.length - 1; });
    } else this.select(i, true);
  };
  Viewer.prototype.showAll = function () {
    if (!this.steps || !this.steps.length) return;
    this.stop();
    this.overlay.hidden = true;
    this.revealTo(this.steps.length - 1);
    this.scrollToLine(this.steps[this.step].a, true);
    this.lineEls.forEach(function (d) { d.classList.remove('pending'); });
    if (this.afterEl) this.afterEl.classList.remove('waiting');
    this.btnNext.disabled = this.step === this.steps.length - 1;
  };

  window.LeanViewer = { Viewer: Viewer, tokenize: tokenize, splitBlocks: splitBlocks, autoExplain: autoExplain, kb: kb, plural: plural, el: el, esc: esc };
})();
