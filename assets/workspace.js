// Home page: problem library with a dossier for each problem.
// Data comes from assets/problems.js (built by research/tools/build_site.py).
(function () {
  'use strict';
  var P = window.PROBLEMS || [];
  const problemCount=P.filter(p=>!p.crossListOf).length;
  var byId = {};
  P.forEach(function (p) { byId[p.id.toLowerCase()] = p; });
  var YEAR = new Date().getFullYear();
  var TABS = [['research', 'Research'], ['cite', 'Cite']];
  var STATE_LABEL = { available: 'Available', planned: 'Planned', progress: 'In progress', none: 'Not solved yet', announced: 'Announced', proposed: 'Proposed' };
  var PAPER_ICON = '<rect x="14" y="8" width="36" height="48" rx="3"/><path d="M22 20h20M22 28h20M22 36h14"/>';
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
    attrs.href = href && !/^(?:https?:|#|\/)/.test(href) ? '/'+href : href;
    if (ext(href)) { attrs.target = '_blank'; attrs.rel = 'noopener'; }
    return el('a', attrs, kids);
  }
  // The problem collections, in the order they appear in the sidebar and on the home page.
  var SETS = [
    ['six', 'Simon’s Six', 'Conjectures by Simon Watts'],
    ['opac', 'OPAC problems', 'Open Problems in Algebraic Combinatorics'],
    ['stanley', 'Stanley problems', 'From Richard Stanley’s list'],
    ['other', 'Other problems', 'Folding, set systems, graphs and more']
  ];
  var SET_SHORT = { opac: 'OPAC', stanley: 'Stanley', other: 'Other', six: 'Simon’s Six' };
  function setName(p) { return SET_SHORT[p.set] || p.set; }

  // ----- links that show only some of the problems, such as /problems/?status=unresolved -----
  // The address keeps the choice, so the list stays narrowed while the reader goes through it.
  const asked = new URLSearchParams(location.search);
  const RESOLVED = ['solved', 'disproved'], UNRESOLVED = ['open', 'partial'];
  const NARROW = {
    set: { names: { six: 'Simon’s Six', opac: 'OPAC', stanley: 'Stanley', other: 'Other problems' }, test: (p, v) => p.set === v },
    status: {
      names: { resolved: 'Solved or disproved', unresolved: 'Open or partly solved', open: 'Open', partial: 'Partly solved', solved: 'Solved', disproved: 'Disproved', pending: 'Announced or proposed' },
      test: (p, v) => p.status === v || v === 'resolved' && RESOLVED.includes(p.status) || v === 'unresolved' && UNRESOLVED.includes(p.status)
    },
    lean: {
      names: { linked: 'With Lean material', full: 'Lean complete', conditional: 'Lean conditional', progress: 'Lean in progress', external: 'External Lean project', files: 'External Lean files', none: 'No Lean project' },
      test: (p, v) => (p.leanSupplement ? 'files' : p.leanStatus) === v || v === 'linked' && (p.leanStatus !== 'none' || p.leanSupplement)
    },
    resource: {
      names: { films: 'With short films', solution: 'With a solution film', partial: 'With a partial solution film', explained: 'With an explained paper', paper: 'With a research paper' },
      test: (p, v) => v === 'films' ? Object.keys(p.videos).length : v === 'solution' || v === 'partial' ? p.videos[v] : p.slots.some(s => s.kind === v && s.href)
    },
    publication: { names: Object.fromEntries(P.map(p => [p.publication.label, p.publication.label])), test: (p, v) => p.publication.label === v },
    date: { names: Object.fromEntries(P.map(p => [p.reviewed, 'Reviewed ' + pretty(p.reviewed)])), test: (p, v) => p.reviewed === v }
  };
  const narrowed = Object.keys(NARROW).filter(k => Object.hasOwn(NARROW[k].names, asked.get(k) || ''));
  const kept = narrowed.length ? '?' + new URLSearchParams(narrowed.map(k => [k, asked.get(k)])) : '';
  const wanted = p => narrowed.every(k => NARROW[k].test(p, asked.get(k)));
  // The problems in the order of the list. The Problems tab opens the first one (library-nav.js has its address).
  const LISTED = SETS.flatMap(c => P.filter(p => p.set === c[0]));

  // ----- sidebar -----
  // The Lean page and the explained papers use this list too (assets/lean/page.js, assets/papers/page.js).
  // Their view says where a row leads and draws the problem. With view.page the page is already there.
  const view = window.libraryView;
  var tree = document.getElementById('tree');
  var searchBox = document.getElementById('q');
  var NAV_KEY = 'nav-closed';
  function closedSets() { try { return JSON.parse(localStorage.getItem(NAV_KEY) || '[]'); } catch (e) { return []; } }
  function setClosed(key, closed) {
    var c = closedSets().filter(function (k) { return k !== key; });
    if (closed) c.push(key);
    try { localStorage.setItem(NAV_KEY, JSON.stringify(c)); } catch (e) { /* private mode */ }
  }
  // The key to the dots. The other two lists have a switch and a key in this place (list.css keeps the same height).
  function statusKey() {
    const row = ([k, name]) => el('li', {}, [el('span', { class: 'dot s-' + k }), name]);   // the words and colours of the overview page
    return el('div', { class: 'list-tools list-tools-key' }, [
      el('p', { text: 'What the dots mean' }),
      el('ul', { class: 'list-key', 'aria-label': 'What the dots mean' }, [['solved', 'Solved or disproved'], ['partial', 'Partly solved'], ['open', 'Still open'], ['pending', 'Proof not yet confirmed']].map(row))
    ]);
  }
  function renderTree(current) {
    tree.textContent = '';
    var q = query.trim().toLowerCase();
    var shown = 0, closed = closedSets();
    if (kept) {
      const n = new Set(P.filter(wanted).map(p => p.crossListOf || p.id)).size;
      tree.appendChild(el('div', { class: 'nav-kept' }, [
        el('p', {}, [el('b', { text: narrowed.map(k => NARROW[k].names[asked.get(k)]).join(' · ') }), ' ' + n + (n === 1 ? ' problem' : ' problems')]),
        link((current || LISTED[0]).page + '#list', {}, ['Show all ' + problemCount])
      ]));
    }
    if(narrow.matches){
      const close=el('button',{class:'navlink',type:'button',text:'Close index'});
      close.onclick=()=>{setSidebar(false);document.getElementById('index-toggle').focus()};
      tree.prepend(close);
    }
    tree.append(view ? view.tools(()=>renderTree(currentProblem())) : statusKey());
    SETS.forEach(function (c) {
      var items = P.filter(function (p) {
        return p.set === c[0] && wanted(p) && (!view || view.wanted(p)) && (!q || contains(p,q));
      });
      if (!items.length) return;
      shown += items.length;
      // A section starts open unless the reader closed it; it always opens while searching
      // or when it holds the problem on screen.
      var open = !!q || !!kept || (current && current.set === c[0]) || closed.indexOf(c[0]) < 0;
      var listId = 'nav-' + c[0];
      var list = el('div', { class: 'items', id: listId, hidden: open ? null : '' });
      items.forEach(function (p) {
        list.appendChild(link(view ? view.href(p) : p.page + kept, { class: 'navlink', title:p.id+' · '+window.titleText(p.title)+' · '+(view ? view.note(p) : p.label), 'aria-current': current === p ? 'page' : null }, [
          el('span', { class: 'dot ' + (view ? view.dot(p) : 's-' + p.status) }), el('span', { class: 'mono', text: p.num }), el('span', { class: 't', html: window.titleHtml(p.title) })
        ]));
      });
      var head = el('button', { type: 'button', class: 'sec-head', 'aria-expanded': String(open), 'aria-controls': listId }, [
        el('span', { class: 'sec-name' }, [el('b', { text: c[1] }), el('small', { text: c[2] })]),
        el('span', { class: 'sec-count mono', text: String(items.length) }),
        el('span', { class: 'chev', 'aria-hidden': 'true' })
      ]);
      head.addEventListener('click', function () {
        var nowOpen = list.hidden;
        list.hidden = !nowOpen;
        head.setAttribute('aria-expanded', String(nowOpen));
        if (!q && !kept) setClosed(c[0], !nowOpen);
      });
      tree.appendChild(el('section', { class: 'navsec set-' + c[0], 'aria-label': c[1] }, [head, list]));
    });
    if (q && !shown) tree.appendChild(el('p', { class: 'nomatch', text: 'No problems match that search.' }));
  }
  searchBox.addEventListener('input', function () {
    query = searchBox.value;
    renderTree(currentProblem());
    nav.querySelector('.nav-inner').scrollTop = 0;
  });
  document.addEventListener('keydown', function (e) {
    if (e.key==='Escape' && currentProblem() && !nav.hidden && (!view?.page || narrow.matches || nav.contains(e.target))) {setSidebar(false);document.getElementById('index-toggle').focus();return}
    if (e.key!=='/' || e.ctrlKey || e.altKey || e.metaKey || /input|textarea|select/i.test(e.target.tagName))return;
    e.preventDefault();
    if(currentProblem()){setSidebar(true);searchBox.focus()}
    else location.href='/problems/?focus=1';
  });
  var main = document.getElementById('main');
  function currentProblem() {
    if(view)return byId[view.current()];
    return byId[location.pathname.split('/').pop().replace(/\.html$/,'')]||null;
  }
  function historyBlock(p) {
    var h = p.history;
    var openNow = !h.solved_by;
    var span = (openNow ? YEAR : h.solved_year) - h.posed_year;
    var label = SOLVED_LABEL[p.status] || (p.label === 'Announced' ? 'Announced by' : p.label === 'Proposed' ? 'Proof proposed by' : 'Status');
    var yr = el('span', { class: 'yr' }, [String(h.posed_year)]);
    if (!h.checked) yr.appendChild(el('span', { class: 'unsure', text: 'Not yet confirmed' }));
    var box = el('section', { class: 'history', 'aria-label': 'History' }, [
      el('div', { class: 'side' }, [el('span', { class: 'k', text: h.origin_label || 'First posed' }), el('span', { class: 'who', text: h.posed_by }), yr]),
      el('div', { class: 'gap' }, [el('b', { text: !h.checked ? 'Dates' : span <= 0 ? 'Same year' : span + (span === 1 ? ' year' : ' years') }), el('span', { text: !h.checked ? 'provisional' : openNow ? 'and counting' : p.status === 'pending' ? 'to announcement' : 'to answer' })]),
      el('div', { class: 'side' }, [
        el('span', { class: 'k', text: label }),
        el('span', { class: 'who ' + (openNow ? 't-open' : 't-' + p.status), text: openNow ? (p.status === 'partial' ? 'Still open, with partial results' : 'Still open') : h.solved_by }),
        el('span', { class: 'yr', text: openNow ? 'Reviewed '+pretty(p.reviewed) : String(h.solved_year) })
      ])
    ]);
    if (h.note) box.appendChild(el('div', { class: 'note', text: h.note }));
    return box;
  }
  // The tile of the Research section: the solution paper, or the best result so far. Lean proofs and explained papers
  // have pages of their own (/lean/ and /read/), so they have no tile here.
  function sourceCard(p) {
    const s = p.slots.find(s => s.kind === 'paper' && s.href);
    const body = el('div', { class: 'body' }, [
      el('span', { class: 'k', text: s?.name || 'Research source' }), el('h3', { html: s ? window.titleHtml(s.title) : 'Not available yet' }),
      el('p', { text: s ? s.meta : 'No solution or partial result is listed.' })
    ]);
    if (s?.also?.length) {
      const section = el('details', {class:'more-links'}, [el('summary', {text: (s.moreName || 'Related sources') + ' (' + s.also.length + ')'})]);
      s.also.forEach(a => section.append(link(a.href,{class:'also'},[a.title])));
      body.append(section);
    }
    if (s) {
      const action = s.action || 'Open original paper';
      body.append(link(s.href, { class: 'go', 'aria-label': action + ' · ' + window.titleText(s.title) }, [action]));
    }
    return el('article', { class: 'slot ' + (s ? 'on' : 'off'), 'aria-disabled': String(!s) }, [
      el('div', { class: 'art k-paper' }, [
        el('span', { 'aria-hidden': 'true', html: '<svg viewBox="0 0 64 64" fill="none" stroke="currentColor" stroke-width="2">' + PAPER_ICON + '</svg>' }),
        el('span', { class: 'state', text: s ? s.badge || STATE_LABEL[s.state] || 'Available' : 'Unavailable' })]),
      body
    ]);
  }
  function copyBtn(textFn, label) {
    var b = el('button', { type: 'button', class: 'copy', text: label });
    b.addEventListener('click', function () {
      var done = function () { b.textContent = 'Copied'; setTimeout(function () { b.textContent = label; }, 1500); };
      const fallback=()=>{const field=el('textarea',{readonly:'',class:'manual-copy','aria-label':'Copy selection'});field.value=textFn();b.parentElement.nextElementSibling.before(field);field.focus();field.select();field.onblur=()=>field.remove();};
      if (navigator.clipboard) navigator.clipboard.writeText(textFn()).then(done, fallback);else fallback();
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
      el('p', null, [el('b', { text: 'Cite this website: ' }), 'Simon Watts (maintainer), Combinatorics Library, https://simonrj.github.io/, ' + YEAR + '.']),
      el('p', { text: 'An independent, AI-assisted catalogue. Check the original sources before citing a result. Entries marked “Not yet confirmed” await a primary source.' }),
      el('p', null, [link('/#guide',null,['Review criteria']), ' · ', link('https://github.com/SimonRJ/SimonRJ.github.io/issues', null, ['Report it on GitHub']), ' · ', link('problems/register.csv', null, ['Progress register (CSV)']), ' · © ' + YEAR + ' Simon Watts'])
    ]);
  }
  var VIEW_KEY = 'problem-view';
  function savedView() { try { var v = localStorage.getItem(VIEW_KEY); return v === 'video' || v === 'illustrated' ? 'video' : 'formal'; } catch (e) { return 'formal'; } }
  function math(node) {
    if (window.renderMathInElement) {
      try {
        window.renderMathInElement(node, { delimiters: [{ left: '$$', right: '$$', display: true }, { left: '$', right: '$', display: false }], throwOnError: false });
      } catch (e) { /* leave the TeX source visible */ }
    }
    return node;
  }
  // A box with two views: the full statement and a film (when there is one).
  // The long films (assets/long) are drawn live. Their scripts are loaded the first time one is wanted.
  let longKit;
  const load = src => new Promise((ok, no) => {
    const css = src.includes('.css'), n = css ? el('link', { rel: 'stylesheet', href: src }) : el('script', { src });
    n.onload = ok; n.onerror = no; document.head.append(n);
  });
  function longView(v) {
    const panel = el('div', { class: 'long-panel panel' }, []), [css, films, kit] = v.long.kit;
    longKit ??= load(css).then(() => window.films ? 0 : load(films)).then(() => load(kit));
    longKit.then(() => window.longFilms.open(panel, v.long.id, v.long.src), () => {
      longKit = undefined; panel.append(el('p', { text: 'This film did not load. Please reload the page.' }));
    });
    return panel;
  }
  function videoView(v, label) {
    if (v.long) return longView(v);
    var vid = el('video', { controls: '', preload: 'none', playsinline: '', poster: '/'+v.poster, 'aria-label': label });
    vid.appendChild(el('source', { src: '/'+v.src, type: 'video/mp4' }));
    vid.appendChild(el('p', null, ['Your browser cannot play this video. ', link(v.src, null, ['Download it'])]));
    const panel = el('div', { class: 'video panel' }, [vid]);
    if (v.captions) {
      const lines = v.captions.map(([seconds, caption]) => {
        const stamp = '0:' + String(Math.floor(seconds)).padStart(2,'0');
        const jump = el('button', {type:'button', text:stamp, 'aria-label':'Play from '+stamp});
        jump.onclick = () => {
          vid.currentTime = seconds;
          vid.scrollIntoView({block:'nearest'});
          vid.play().catch(() => vid.focus());
        };
        return el('li',{},[jump,el('span',{text:caption})]);
      });
      panel.append(el('details',{class:'film-script'},[
        el('summary',{text:'Read the captions'}),el('ol',{},lines)
      ]));
    }
    return panel;
  }
  function twoWay(title, label, formalNode, video, videoLabel, formalName) {
    var box = el('section', { class: 'problem-box', 'aria-label': title });
    var head = el('div', { class: 'pb-head' }, [el('h2', { text: title })]);
    var body = el('div', { class: 'pb-body' });
    var views = [['formal', formalName || 'Full statement'], ['video', 'Video']];
    var btns = [];
    if (video) {
      var seg = el('div', { class: 'seg', role: 'group', 'aria-label': label });
      btns = views.map(function (v) {
        var b = el('button', { type: 'button', text: v[1] });
        b.addEventListener('click', function () { show(v[0]); try { localStorage.setItem(VIEW_KEY, v[0]); } catch (e) {} });
        seg.appendChild(b);
        return b;
      });
      head.appendChild(seg);
    }
    function show(which) {
      if (!video) which = 'formal';
      body.querySelectorAll('video').forEach(function (v) { v.pause(); });
      btns.forEach(function (b, i) { b.setAttribute('aria-pressed', String(views[i][0] === which)); });
      body.textContent = '';
      body.appendChild(which === 'video' ? videoView(video, videoLabel) : formalNode());
      math(body);
    }
    show(location.hash==='#question' ? 'formal' : location.hash==='#video' && title==='The problem' ? 'video' : savedView());
    box.appendChild(head);
    box.appendChild(body);
    return box;
  }
  function formalView(f, url, kicker) {
    var defs = el('div', { class: 'defs' }, (f.definitions || []).map(function (d) { return el('p', { text: d }); }));
    var src = el('p', { class: 'src' }, ['Source · ' + f.source.replace(/[.]$/,'') + '. ', link(f.sourceURL || url, null, ['Open the source'])]);
    if (!f.checked) src.appendChild(el('span', { class: 'unsure', text: 'Not yet confirmed' }));
    var kids = [defs, el('div', { class: 'stmt', text: f.statement })];
    if (f.note) kids.push(el('div', { class: 'defs' }, [el('p', { text: f.note })]));
    if (f.known) kids.push(el('div', { class: 'known' }, [el('h3', { text: 'What is known' })].concat(f.known.map(function (k) { return el('p', { text: k }); }))));
    if (f.table) {
      var t = f.table;
      kids.push(el('figure', { class: 'stable' }, [
        el('div', { class: 'stable-scroll' }, [el('table', {}, [
          el('thead', {}, [el('tr', {}, t.headers.map(function (h) { return el('th', { text: h }); }))]),
          el('tbody', {}, t.rows.map(function (r) { return el('tr', {}, r.map(function (c) { return el('td', { text: c }); })); }))
        ])]),
        el('figcaption', { text: t.caption + (t.note ? ' ' + t.note : '') })
      ]));
    }
    if (f.caveat) kids.push(el('p', { class: 'caveat', text: f.caveat }));
    kids.push(src);
    return el('div', { class: 'formal panel' }, kids);
  }
  function statementBlock(p) {
    var st = p.statement;
    return twoWay('The problem', 'How to show the problem',
      function () { return formalView(st.formal, p.cite.original.url); },
      p.videos.problem, 'One-minute video explaining ' + p.id);
  }
  // Partly solved problems: what is known and what is left, as text and as a film.
  function partialBlock(p) {
    var part = p.statement.partial;
    if (!part) return null;
    function list(title, items) {
      return el('div', { class: 'known' }, [el('h3', { text: title }), el('ul', {}, items.map(function (x) {
        return el('li', {}, [x[0]].concat(x[1] ? [el('small', { text: ' ' + x[1] })] : []));
      }))]);
    }
    return twoWay('Partial solution', 'How to show the partial solution',
      function () { return el('div', { class: 'formal panel partial' }, [list('Solved so far', part.solved), list('Still open', part.open)]); },
      p.videos.partial, 'Video explaining what is solved and what is open in ' + p.id, 'Summary');
  }
  function solutionBlock(p) {
    var so = p.statement.solution;
    if (!so) return null;
    var title = p.status === 'disproved' ? 'The disproof' : p.label === 'Announced' ? 'The announced answer' : p.label === 'Proposed' ? 'The proposed answer' : 'The solution';
    var url = p.cite.solutions.length ? p.cite.solutions[0].url : p.page;
    return twoWay(title, 'How to show the solution',
      function () { return formalView(so.formal, url); },
      p.videos.solution, 'Video explaining the answer to ' + p.id);
  }
  // Two independent solutions of one problem, side by side.
  function comparisonBlock(p) {
    const c = p.statement.comparison;
    if (!c) return null;
    const names = c.papers.map(x => x.name), cell = (cls, name, t) => el('div', { class: cls }, [el('b', { text: name }), el('span', { text: t })]);
    return math(el('section', { class: 'problem-box compare', id: 'compare', 'aria-label': c.title }, [
      el('div', { class: 'pb-head' }, [el('h2', { text: c.title })]),
      el('div', { class: 'pb-body' }, [
        el('p', { text: c.intro }),
        el('div', { class: 'cmp-papers' }, c.papers.map(x => el('article', {}, [
          el('h3', { text: x.name }), el('p', { class: 'small', text: x.meta }),
          el('ol', {}, x.steps.map(s => el('li', { text: s }))),
          el('p', { class: 'cmp-links' }, [link(x.read, { class: 'cmp-read' }, ['Read it explained']), link(x.source, {}, ['Original paper'])])
        ]))),
        el('h3', { text: 'What they share' }), el('ul', {}, c.same.map(s => el('li', { text: s }))),
        el('h3', { text: 'What is different' }),
        el('div', { class: 'cmp-rows' }, c.rows.map(r => el('div', { class: 'cmp-row' }, [el('h4', { text: r[0] }), cell('a', names[0], r[1]), cell('b', names[1], r[2])]))),
        el('h3', { text: 'Released on the same day' }), el('p', { text: c.timing.text }),
        el('ol', { class: 'cmp-time' }, c.timing.events.map(e => el('li', {}, [el('b', { text: e[0] }), el('span', { text: e[1] })]))),
        el('p', { class: 'small', text: c.timing.note })
      ])
    ]));
  }
  const quickLinks=main.querySelector('.static-record .paper-actions');
  const preview=main.querySelector('.static-record .paper-preview');
  const more=main.querySelector('.static-record .paper-more');
  // The part under the Research and Cite tabs.
  function tabPanel(p, tab) {
    var panel;
    if (tab === 'cite') {
      panel = el('div', { class: 'cite' }, [
        el('h2', { text: 'Original question' }),
        citeBlock(p.cite.original),
        el('h2', { text: p.status === 'pending' ? (p.label === 'Announced' ? 'Announcement' : 'Proposed proof') : p.cite.solutions.length > 1 ? 'Solution papers' : 'Solution paper' })
      ].concat(p.cite.solutions.length ? p.cite.solutions.map(citeBlock) : [el('p', { class: 'small', text: 'No complete solution citation is listed for ' + p.id + '.' })]));
    } else {
      panel = el('div', {class:'slots'}, [sourceCard(p)]);
    }
    panel.classList.add('panel');
    return math(panel);
  }
  // Changes only the part under the tabs. The rest of the page, a playing film too, stays as it is, and so does the reader's place.
  function showTab(p, tab) {
    const tabs = main.querySelector('.tabs'), old = tabs.nextElementSibling, now = tabs.querySelector('.tab[aria-current]');
    if (now.id === tab) return;
    const at = scrollY, inside = old.contains(document.activeElement), panel = tabPanel(p, tab);
    now.removeAttribute('aria-current');
    document.getElementById(tab).setAttribute('aria-current', 'page');
    old.replaceWith(panel);
    // Cite and Research differ in height. Near the end of the page the shorter one gets room below it, or the page would slide down.
    const short = at + Math.max(innerHeight, document.documentElement.clientHeight) - document.documentElement.scrollHeight;
    if (short > -1) panel.style.minHeight = Math.ceil(panel.getBoundingClientRect().height + short + 1) + 'px';   // 1 for rounding
    if (Math.abs(scrollY - at) > .5) scrollTo({ top: at, behavior: 'instant' });
    if (inside) document.getElementById(tab).focus({ preventScroll: true });
  }
  // A click on a tab makes a new address without the browser's own jump to it. Both entries are marked, so that Back and Forward
  // between them change the tab and nothing else. Links to #research and #cite from elsewhere still move to the tabs.
  let tabEntry = !!history.state?.tabs, tabsAt = null;
  function chooseTab(e, p, tab) {
    if (e.button || e.metaKey || e.ctrlKey || e.shiftKey || e.altKey) return;
    e.preventDefault();
    const a = e.currentTarget, state = { ...history.state, tabs: true };
    tabEntry = true;
    a.focus({ preventScroll: true });
    if (a.getAttribute('aria-current')) { history.replaceState(state, '', a.href); return; }
    history.replaceState(state, '');
    history.pushState(state, '', a.href);
    showTab(p, tab);
  }
  function renderProblem(p, tab) {
    var idx = P.indexOf(p);
    var same = P.filter(function (x) { return x.set === p.set; });
    var base = p.page + location.search;

    var strip = el('div', { class: 'strip', role: 'list', 'aria-label': 'Problems in ' + setName(p) });
    same.forEach(function (x) {
      strip.appendChild(link(x.page, { class: 'dot s-' + x.status, role: 'listitem', 'aria-label': x.id + ' · ' + x.label, title: x.id + ' · ' + window.titleText(x.title), 'aria-current': x === p ? 'page' : null }));
    });
    var tabs = el('nav', { class: 'tabs', 'aria-label': 'Sections' });
    TABS.forEach(function (t) {
      var a = link(base + '#' + t[0], { id:t[0], class: 'tab', 'aria-current': tab === t[0] ? 'page' : null }, [t[1]]);
      a.addEventListener('click', e => chooseTab(e, p, t[0]));
      tabs.appendChild(a);
    });
    var panel = tabPanel(p, tab);
    var prev = P[(idx + P.length - 1) % P.length], next = P[(idx + 1) % P.length];
    // The animation of this problem, from assets/films. It is only there when the page has loaded one.
    const film = window.films && window.films.section(p.id.toLowerCase());
    main.textContent = '';
    [
      el('div', { class: 'crumbs' }, [el('span', { text: setName(p) }), el('span', { 'aria-hidden': 'true', text: '/' }), el('span', { text: p.topic }), el('span', { 'aria-hidden': 'true', text: '/' }), el('span', { class: 'mono', text: p.id })]),
      el('section', { class: 'hero' }, [

        el('h1', { html: window.titleHtml(p.title) }),
        scopeBlock(p),
        el('nav',{class:'record-links','aria-label':'Jump to'},[
          film && link(base+'#film',{},['Animation']),
          link(base+'#question',{},['Statement']),
          link(base+'#video',{},['Video']),
          p.statement.comparison && link('#compare',{},['Two solutions']),
          link(base+'#research',{},['Research']),
          link(base+'#cite',{},['Cite'])
        ].filter(Boolean)),
        el('p',{class:'record-summary',text:p.explain}),
        quickLinks || document.createTextNode(""),
        preview || document.createTextNode(""),
        literature(p),
        historyBlock(p),
        el('span', { class: 'strip-label', text: p.set === 'six' ? 'Where it sits in Simon’s Six' : 'Where it sits among the ' + same.length + ' ' + setName(p) + ' problems' }),
        strip
      ]),
      film,
      statementBlock(p),
      partialBlock(p),
      solutionBlock(p),
      comparisonBlock(p),
      tabs, panel, more,
      el('nav', { class: 'pager', 'aria-label': 'Next and previous problems' }, [
        link(prev.page, null, [el('span', { text: '← Previous' }), prev.id]),
        link(next.page, null, [el('span', { text: 'Next →' }), next.id])
      ])
    ].filter(Boolean).forEach(function (n) { main.appendChild(n); });
    main.appendChild(siteFooter());
  }
  function pretty(date) {
    return new Date(date+'T12:00:00Z').toLocaleDateString('en-AU',{day:'numeric',month:'short',year:'numeric',timeZone:'UTC'});
  }
  function contains(p,q) {
    const id=window.libraryProblemId(q);
    if(id)return p.id.toLowerCase()===id;
    const norm = s=>s.normalize('NFD').replace(/[\u0300-\u036f]/g,'').replace(/[-–—’']/g,' ').toLowerCase();
    const field=norm([p.id,p.title,window.titleText(p.title),p.topic,p.history.posed_by,p.history.solved_by,...p.cite.solutions.map(s=>s.text),view?view.text(p):''].join(' '));
    return norm(q).trim().split(/\s+/).every(word=>field.includes(word));
  }
  function scopeBlock(p) {
    const l=p.leanStatus, pub=p.publication;
    const lean = p.slots.find(s=>s.kind==='lean');
    const row=(k,v,href,cls='')=>el('div',{class:'metric '+cls},[
      el('span',{class:'metric-label',text:k}),
      href?link(href,{class:'metric-value'},[v]):el('b',{class:'metric-value',text:v})
    ]);
    return el('section',{class:'evidence-line','aria-label':'Record status'},[
      row('Problem',p.label,null,'t-'+p.status),
      row('Lean coverage',p.leanLabel,lean?.href||p.leanSupplement,'scope-'+l),
      row('Publication record',pub.label,pub.url)
    ]);
  }
  function literature(p) {
    const pub=p.publication;
    const list=el('div',{class:'sources'},[]);
    const urls=new Set([p.cite.original.url,...p.sources]);
    if (pub.url) urls.add(pub.url);
    for(const c of p.cite.solutions)urls.add(c.url);
    const heading={'OPAC-038':'Theorem A holds at a fixed length constant. The extension to 1 − 1/e and the limit 100% are proved separately, in Other-04 and Other-03.','Other-04':'The Lean project proves Proposition 2 and its consequences with no open assumption. It reuses the OPAC-038 project.','Other-03':'The Lean project reuses the block rows of Other-04.'};
    if(p.relatedFilm)list.append(el('p',{class:'scope-note'},['Same question, another film · ',link(p.relatedFilm.href+'#video',{},[p.relatedFilm.id+' · '+p.relatedFilm.text])]));
    if(p.leanSupplement)list.append(el('p',{class:'scope-note'},[link(p.leanSupplement,{},['External Lean evidence']), ' · ',p.publication.leanScope||'The library has not run its own build and axiom checks on these files.']));
    if(heading[p.id])list.append(el('p',{class:'scope-note',text:heading[p.id]}));
    if(p.id==='OPAC-038')list.append(el('p',{class:'related'},[
      link('/lean/#opac-038/Proof/AllDegrees.lean:L19',{},['Theorem A in Lean']),link('/problems/other-03.html',{},['Extremal question']),link('/problems/other-04.html',{},['Proposition 2'])
    ]));
    if(pub.note)list.append(el('p',{class:'pub-note'},[pub.url?link(pub.url,{},[pub.note]):pub.note]));
    const details=el('details',{},[el('summary',{text:'Sources and review · '+pretty(p.reviewed)})]);
    const refs=el('ol');
    for (const url of urls) {
      if(!/^https?:\/\//.test(url))continue;
      const citation=[p.cite.original,...p.cite.solutions].find(c=>c.url===url);
      refs.append(el('li',{},[link(url,{},[citation?citation.text:url.replace(/^https?:\/\//,'')])]));
    }
    details.append(refs,link('/#guide',{},['How the status labels work']));
    list.append(details);return list;
  }
  const nav=document.getElementById('nav');
  const narrow=matchMedia('(max-width: 960px)');
  let hiddenIndex=false;
  // Each explained paper is a page of its own. A click in the list says how far the list was scrolled, for the next page.
  const LEFT='list-left-at';
  let leftAt=null;
  try{const at=sessionStorage.getItem(LEFT);sessionStorage.removeItem(LEFT);if(at!==null&&view)leftAt=+at}catch(e){}
  if(view)tree.addEventListener('click',e=>{
    if(e.target.closest('a.navlink'))try{sessionStorage.setItem(LEFT,nav.querySelector('.nav-inner').scrollTop)}catch(e){}
  });
  try{hiddenIndex=localStorage.getItem('indexHidden')==='1'}catch(e){}
  function setSidebar(open) {
    const toggle=document.getElementById('index-toggle');
    nav.hidden=!open;
    if(!open && history.state?.list)history.replaceState(history.state.tabs?{tabs:true}:null,'');
    if(!toggle)return;
    toggle.setAttribute('aria-expanded',String(open));
    toggle.textContent=open?'Hide index':'Show index';
    document.body.classList.toggle('index-open',open);
    view?.sidebar?.(open);
  }
  function sidebar() {
    const toggle=el('button',{type:'button',id:'index-toggle','aria-controls':'nav'});
    main.querySelector('.crumbs').prepend(toggle);
    toggle.onclick=()=>{
      setSidebar(nav.hidden);
      if(!narrow.matches){hiddenIndex=nav.hidden;try{localStorage.setItem('indexHidden',hiddenIndex?'1':'0')}catch(e){}}
      if(narrow.matches && !nav.hidden){searchBox.focus();nav.scrollIntoView({block:'start'})}
    };
    // The Problems tab always shows the list, also on a phone and also after the reader has hidden it.
    const list=!!history.state?.list;
    if(list && hiddenIndex){hiddenIndex=false;try{localStorage.setItem('indexHidden','0')}catch(e){}}
    setSidebar(list || !narrow.matches && !hiddenIndex);
    const a=tree.querySelector('[aria-current="page"]');
    if(a&&!nav.hidden){const node=nav.querySelector('.nav-inner');const down=a.getBoundingClientRect().bottom-node.getBoundingClientRect().top+node.scrollTop;node.scrollTop=down<node.clientHeight?0:down-node.clientHeight/2}
    keepList(leftAt);leftAt=null;
  }
  // Keeps the list where the reader left it, as long as the chosen problem is in sight.
  function keepList(top) {
    const row=tree.querySelector('[aria-current="page"]'), index=nav.querySelector('.nav-inner');
    if(top===null||!row||nav.hidden)return;
    const middle=index.scrollTop;index.scrollTop=top;
    const a=row.getBoundingClientRect(),b=index.getBoundingClientRect();
    if(a.top<b.top+60||a.bottom>b.bottom)index.scrollTop=middle;
  }
  narrow.addEventListener('change',()=>{if(currentProblem()){renderTree(currentProblem());setSidebar(!!history.state?.list||!narrow.matches&&!hiddenIndex)}});
  // /problems/ has no page of its own. It opens the first problem beside the list, or the first of those asked for.
  function openList() {
    if(asked.get('sort')==='recent' && !kept){location.replace('/updates/');return;}
    const q=(asked.get('q')||'').trim().toLowerCase();
    const p=LISTED.find(p=>wanted(p) && (!q || contains(p,q))) || LISTED[0];
    const extra=new URLSearchParams(kept);
    if(q)extra.set('q',q);
    if(asked.has('focus'))extra.set('focus','1');
    location.replace(p.page+(extra.size?'?'+extra:'')+'#list');
  }
  function routeView() {
    const p=currentProblem(), index=nav.querySelector('.nav-inner'), top=index.scrollTop;
    // Without a problem in the address, this is the tab in the top bar: it shows the list, also on a phone.
    if(!view.page && !location.hash && !history.state)history.replaceState({list:true},'');
    const moved=main.childElementCount && !main.querySelector('.static-record');
    if(!view.render(main,p,siteFooter()))return;
    renderTree(p);sidebar();
    window.setLibrarySection?.(view.section);
    if(!moved||view.page)return;
    keepList(top);
    if(!/[/]/.test(location.hash)){scrollTo(0,0);main.focus({preventScroll:true})}
  }
  function toTabs() {
    main.querySelector('.tabs').scrollIntoView({block:'start'});
    main.querySelector('.tab[aria-current]').focus({preventScroll:true});
  }
  function route() {
    if(view){routeView();return}
    const legacy=location.hash.slice(1).toLowerCase().split('/');
    if(Object.hasOwn(byId,legacy[0])) {location.replace(byId[legacy[0]].page+(legacy[1]==='cite'?'#cite':''));return;}
    if(legacy[0]==='problems'){location.replace(LISTED[0].page+'#list');return;}
    if(legacy[0]==='main' && !main.querySelector('.static-record')){main.focus();return;}
    if(window.leaveWelcome)window.leaveWelcome();
    const p=currentProblem();
    let section='problems';
    if(p){
      const tab=legacy[0]==='cite'?'cite':'research';
      const list=legacy[0]==='list';
      if(main.querySelector('.tabs') && (history.state?.tabs || ['','research','cite'].includes(legacy[0]))){
        showTab(p,tab);
        if(history.state?.tabs){
          if(history.state.list && nav.hidden)setSidebar(true);
          if(tabsAt!==null)scrollBy({top:main.querySelector('.tabs').getBoundingClientRect().top-tabsAt,behavior:'instant'});
          tabsAt=null;
          return;
        }
        setSidebar(!!history.state?.list || !narrow.matches && !hiddenIndex);
        if(legacy[0])toTabs();
        return;
      }
      // The address loses #list, so that the tab works again on this page. The history entry remembers the open list.
      if(list){history.replaceState({list:true},'',location.pathname+location.search);scrollTo(0,0)}
      renderProblem(p,tab);
      renderTree(p);sidebar();
      const box=main.querySelector('.problem-box:not(.film-box)');
      box.id='question';
      if(legacy[0]==='film')main.querySelector('.film-box')?.scrollIntoView({block:'start'});
      else if(legacy[0]==='question'||legacy[0]==='video'){
        box.tabIndex=-1;
        box.scrollIntoView({block:'start'});
        box.focus({preventScroll:true});
      }else if(['cite','research'].includes(legacy[0])){
        toTabs();
      }
    }else if(document.body.dataset.view==='problems'){openList();return}
    else{
      section=/^#(guide|w-)/.test(location.hash)?'guide':'home';
      window.renderWelcome(main,siteFooter());
      if(/^#w-/.test(location.hash))document.getElementById(location.hash.slice(1))?.scrollIntoView();
    }
    window.setLibrarySection?.(section);
  }
  if(!view?.page)document.querySelector('.skip').onclick=e=>{e.preventDefault();main.focus();main.scrollIntoView()};
  window.addEventListener('hashchange',route);
  // Back and Forward between the tabs. The part under them changes before the browser goes to the place it remembers. That place is
  // old when a film above has been opened or closed since, so tabs that are in sight are put back where they were (in route).
  window.addEventListener('popstate',()=>{
    const from=tabEntry, tabs=main.querySelector('.tabs');
    tabEntry=!!history.state?.tabs;tabsAt=null;
    if(!tabEntry || view || !tabs)return;
    const at=tabs.getBoundingClientRect();
    if(from && at.bottom>0 && at.top<innerHeight)tabsAt=at.top;
    showTab(currentProblem(),location.hash==='#cite'?'cite':'research');
  });
  if(asked.get('q') && currentProblem())searchBox.value=query=asked.get('q');
  route();
  if(asked.has('focus') && currentProblem())searchBox.focus();
})();
