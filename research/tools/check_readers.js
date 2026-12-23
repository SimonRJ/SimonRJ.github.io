// Checks every explained-paper reader (read/*.html) for maths that would not display.
//
//   npm install jsdom acorn acorn-walk playwright     (once, anywhere on NODE_PATH)
//   python3 -m http.server 8123 &          (from the repository root)
//   node research/tools/check_readers.js   (exit code 1 if anything is wrong)
//
// Three kinds of check:
// 1. Source: a "<" or ">" inside $...$ in an HTML page or explanation is read by the browser as the
//    start of a tag and cuts the formula off. Write \lt and \gt instead.
// 2. Source: an explanation in a '...' or "..." JavaScript string loses its TeX backslashes
//    ('$\lambda$' becomes "$lambda$"). Write TeX only in R`...` or String.raw`...` strings.
// 3. Rendered: each page is loaded in jsdom, KaTeX runs, every region's explanation panel, the
//    glossary and the intro are opened, and the script reports KaTeX errors, leftover $ or TeX
//    commands in the text, stray elements made from maths, and regions without explanations.
'use strict';
const fs = require('fs'), path = require('path');
const acorn = require('acorn'), walk = require('acorn-walk');
const { JSDOM, VirtualConsole } = require('jsdom');
const ROOT = path.resolve(__dirname, '../..');
const BASE = process.env.READER_BASE || 'http://127.0.0.1:8123';
let failures = 0;
function fail(where, what) { failures++; console.log('  ' + where + ': ' + what); }

function mathSegments(text) {
  const out = [];
  const re = /\$\$([\s\S]+?)\$\$|(?<![\\$])\$([^$\n]+?)\$/g; let m;
  while ((m = re.exec(text))) out.push({ body: m[1] !== undefined ? m[1] : m[2], at: m.index });
  return out;
}
function lineAt(text, i) { return text.slice(0, i).split('\n').length; }

function sourceChecks(page) {
  const html = path.join(ROOT, 'read', page + '.html');
  const src = fs.readFileSync(html, 'utf8');
  const body = src.slice(src.indexOf('<body'));
  mathSegments(body).forEach(s => { if (/<[A-Za-z!\/?]/.test(s.body)) fail(page + '.html:' + (lineAt(src, src.indexOf('<body') + s.at)), 'a "<" in maths starts an HTML tag; use \\lt: ' + s.body.slice(0, 80)); });
  const scripts = [...src.matchAll(/src="\.\.\/assets\/papers\/([^"?]+\.js)/g)].map(m => m[1]).filter(f => !/-(viz|data)\.js$/.test(f));
  scripts.forEach(f => {
    const file = path.join(ROOT, 'assets/papers', f), js = fs.readFileSync(file, 'utf8');
    const ast = acorn.parse(js, { ecmaVersion: 'latest', locations: true });
    const rawq = new Set();
    walk.full(ast, n => { if (n.type === 'TaggedTemplateExpression') n.quasi.quasis.forEach(q => rawq.add(q)); });
    const lt = (raw, line) => mathSegments(raw).forEach(s => { if (/<[A-Za-z!\/?]/.test(s.body)) fail(f + ':' + line, 'a "<" in maths starts an HTML tag; use \\lt: ' + s.body.slice(0, 80)); });
    const lost = (raw, line) => { if (raw.includes('$') && /(^|[^\\])(\\\\)*\\[a-zA-Z]/.test(raw)) fail(f + ':' + line, 'TeX in a string that is not String.raw, so its backslashes are lost: ' + raw.slice(0, 80)); };
    walk.full(ast, n => {
      if (n.type === 'Literal' && typeof n.value === 'string') { lost(n.raw.slice(1, -1), n.loc.start.line); lt(n.value, n.loc.start.line); }
      else if (n.type === 'TemplateElement') { if (!rawq.has(n)) lost(n.value.raw, n.loc.start.line); lt(n.value.raw, n.loc.start.line); }
    });
  });
}

const LOST = /(^|[\s0-9(){}=,+\-])(lambda|frac|times|cdots?|ldots|dots|mathbb|mathrm|mathcal|binom|sum|prod|alpha|beta|gamma|delta|epsilon|varepsilon|theta|rho|sigma|tau|lfloor|rfloor|lceil|rceil|infty|sqrt|equiv|pmod|bmod|tfrac|dfrac|operatorname|qquad|ell|chi|vdash|approx|leq|geq|neq|nu|le|ge|lt|gt)(?![a-zA-Z])/;
function scanNode(root, where, win) {
  const doc = root.ownerDocument;
  root.querySelectorAll('.katex-error').forEach(e => fail(where, 'KaTeX error: ' + (e.getAttribute('title') || e.textContent).slice(0, 120)));
  root.querySelectorAll('annotation').forEach(a => {
    const t = a.textContent;
    if (/[\x00-\x08\x0b\x0c\x0e-\x1f]/.test(t) || LOST.test(t.replace(/\\(text|mathrm|operatorname)\{[^}]*\}/g, ''))) fail(where, 'TeX lost a backslash: ' + t.slice(0, 100));
  });
  root.querySelectorAll('*').forEach(e => {
    if (e.namespaceURI !== 'http://www.w3.org/1999/xhtml' || e.closest('.katex-mathml')) return;
    if (e instanceof win.HTMLUnknownElement || /[^a-z0-9-]/i.test(e.localName)) fail(where, 'stray element <' + e.localName + '> made from maths');
  });
  const tw = doc.createTreeWalker(root, 4); let n;
  while ((n = tw.nextNode())) {
    const p = n.parentElement;
    if (!p || p.closest('.katex, script, style, code, pre, .url, textarea')) continue;
    const t = n.nodeValue;
    if (/[\x00-\x08\x0b\x0c\x0e-\x1f]/.test(t) || /\$/.test(t) || /\\[a-zA-Z]{2,}|\\[{}\[\]()]|[_^]\{/.test(t)) fail(where, 'TeX shown as text: ' + JSON.stringify(t.trim().slice(0, 100)));
  }
}

async function renderChecks(page) {
  const html = fs.readFileSync(path.join(ROOT, 'read', page + '.html'), 'utf8');
  if (html.includes('id="transcript"')) {
    // Native editions load their pinned article asynchronously. Exercise these
    // in Chromium, which also implements MathML and IntersectionObserver.
    const { chromium } = require('playwright');
    const browser = await chromium.launch({executablePath: process.env.CHROMIUM || undefined});
    try {
      const t = await browser.newPage();
      t.on('pageerror', e=>fail(page,String(e)));
      await t.goto(BASE + '/read/' + page + '.html',{waitUntil:'domcontentloaded'});
      await t.waitForSelector('#panelIn h2',{timeout:60000});
      const result = await t.evaluate(()=>{
        const regions=Array.from(document.querySelectorAll('#paper [data-r]'));
        const math=document.querySelectorAll('#transcript [data-tex]');
        const issues=[];
        if (!math.length || document.querySelector('.tex-source,.leaf,iframe,.katex-error')) issues.push('missing or unrendered mathematics');
        if (regions.some(r=>!PAPER.x[r.dataset.r]?.say)) issues.push('unannotated region');
        for(const n of [math[0],math[Math.floor(math.length/2)],math[math.length-1]]) {
          n?.click();
          if(!n?.classList.contains('sel') || !document.querySelector('#panelIn .p-say')) issues.push('selection failed');
        }
        return {count:regions.length,issues};
      });
      result.issues.forEach(issue=>fail(page,issue));
      console.log(page+': '+result.count+' native regions');
    } finally { await browser.close(); }
    return;
  }
  const errors = [];
  const vc = new VirtualConsole(); vc.on('jsdomError', e => errors.push(String(e.message || e)));
  const dom = await JSDOM.fromURL(BASE + '/read/' + page + '.html', { runScripts: 'dangerously', resources: 'usable', pretendToBeVisual: true, virtualConsole: vc });
  const win = dom.window; win.HTMLElement.prototype.scrollIntoView = function () {};
  await new Promise(r => win.addEventListener('load', r)); await new Promise(r => setTimeout(r, 300));
  const doc = win.document, P = win.PAPER;
  if (!P) { fail(page, 'page did not load its explanations'); return; }
  scanNode(doc.getElementById('paper'), page + ' paper', win);
  scanNode(doc.getElementById('glossList'), page + ' glossary', win);
  const regions = [...doc.querySelectorAll('#paper [data-r]')], ids = new Set(regions.map(r => r.dataset.r));
  Object.keys(P.x).forEach(k => { if (!ids.has(k)) fail(page, 'explanation with no region: ' + k); });
  regions.forEach(r => { if (!P.x[r.dataset.r] && !/^ref\d/.test(r.dataset.r)) fail(page, 'region with no explanation: ' + r.dataset.r); });
  const panel = doc.getElementById('panelIn');
  for (const r of regions) {
    const key = r.dataset.r, where = page + ' panel ' + key;
    r.dispatchEvent(new win.MouseEvent('click', { bubbles: true }));
    if (P.original && P.x[key]) {
      // jsdom exercises the real sidebar and positioned hit areas without fetching the PDF.
      const note = P.x[key], leaf = doc.querySelector('.leaf[data-page="' + note.page + '"]');
      if (!r.classList.contains('sel') || !leaf?.querySelector('.ink-mark.selected'))
        fail(where, 'click did not highlight the original page');
      if (panel.querySelector('.part-line a')?.href !== P.pdf + '#page=' + note.page)
        fail(where, 'incorrect original page link');
      if (note.detail && !panel.querySelector('.p-detail')) fail(where, 'missing explanation');
      if (note.viz && !panel.querySelector('#viz.demo')) fail(where, 'missing illustration');
    }
    scanNode(panel, where, win);
  }
  if (P.intro) { const d = doc.createElement('div'); d.innerHTML = P.intro; win.renderMathInElement(d, { delimiters: [{ left: '$$', right: '$$', display: true }, { left: '$', right: '$', display: false }], throwOnError: false }); scanNode(d, page + ' intro', win); }
  [...new Set(errors)].forEach(e => fail(page, 'script error: ' + e.slice(0, 120)));
  console.log(page + ': ' + regions.length + ' regions and explanations opened');
  win.close();
}

(async () => {
  const pages = process.argv.slice(2).length ? process.argv.slice(2) : fs.readdirSync(path.join(ROOT, 'read')).filter(f => f.endsWith('.html')).map(f => f.slice(0, -5));
  for (const p of pages) {
    const html = fs.readFileSync(path.join(ROOT,'read',p+'.html'),'utf8');
    if (html.includes('http-equiv="refresh"')) continue;
    if (!html.includes('id="transcript"')) sourceChecks(p);
    await renderChecks(p);
  }
  console.log(failures ? failures + ' problem(s) found' : 'Reader checks passed');
  process.exit(failures ? 1 : 0);
})();
