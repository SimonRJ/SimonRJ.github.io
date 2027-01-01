#!/usr/bin/env python3
"""Regression checks for the published Combinatorics Library.

Run after build_site.py. No dependencies for static checks. To also test the
rendered site, install Python Playwright and Chromium and add --browser. Use
--chromium /path/to/chromium for a system installation. Media are not fetched.
"""
import argparse
import csv
import json
import re
import subprocess
import sys
import threading
import xml.etree.ElementTree as ET
from collections import Counter
from functools import partial
from hashlib import sha256
from html.parser import HTMLParser
from http.server import SimpleHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path
from urllib.parse import urljoin, urlsplit

ROOT = Path(__file__).resolve().parents[2]
ORIGIN = "https://simonrj.github.io"
PROBLEM = re.compile(r"/problems/(?:opac-\d+|stanley-\d+|other-\d+|ss-\d+)\.html$")
errors = []


def check(ok, message):
    if not ok:
        errors.append(message)


def data(filename, name):
    js = (ROOT / filename).read_text(encoding="utf-8")
    items = json.loads(js.split("window." + name, 1)[1].split("=", 1)[1].strip().rstrip(";"))
    by_id = {p["id"]: p for p in items}
    check(len(items) == len(by_id) > 0, f"{filename}: missing or duplicate records")
    return by_id


class Document(HTMLParser):
    def __init__(self, url):
        super().__init__()
        self.url, self.title, self.text = url, "", ""
        self.links, self.canonical, self.ids = set(), [], set()
        self.description = self.in_title = self.skip = False

    def handle_starttag(self, tag, attrs):
        a = dict(attrs)
        if tag in {"script", "style", "template"}:
            self.skip = True
        if self.skip:
            return
        if "id" in a:
            check(a["id"] not in self.ids, f"{self.url}: duplicate id {a['id']}")
            self.ids.add(a["id"])
        if tag == "title":
            self.in_title = True
        if tag == "meta" and a.get("name") == "description":
            self.description = bool(a.get("content", "").strip())
        if tag == "meta" and a.get("name") == "robots":
            check("noindex" not in a.get("content", "").lower(), f"{self.url}: noindex")
        if tag == "link" and a.get("rel") == "canonical":
            self.canonical.append(a.get("href"))
        if tag == "a" and a.get("href"):
            target = urlsplit(urljoin(ORIGIN + self.url, a["href"]))
            if target.hostname == urlsplit(ORIGIN).hostname:
                self.links.add(target.path)

    def handle_endtag(self, tag):
        if tag in {"script", "style", "template"}:
            self.skip = False
        if tag == "title":
            self.in_title = False

    def handle_data(self, data):
        if self.in_title:
            self.title += data
        elif not self.skip:
            self.text += " " + data


def check_native(slug, guide, html, config):
    check('id="transcript"' in html and 'papers/native.js?' in html, slug + ': native reader missing')
    check(not any(k in html for k in ['papers/original.js', 'class="leaf"', '<iframe', 'pdfjs/']),
          slug + ': PDF overlay in reader')
    if config.get('companion'):
        # Independent guides never load the paper itself.
        check(not config['source'], slug + ': guide loads the full text')
    elif guide['edition'].startswith('arXiv '):
        check(config['source']=='https://arxiv.org/html/'+guide['edition'].split()[1],
              slug + ': unexpected arXiv edition')
    else:
        original=(ROOT/'assets/papers'/(slug+'-text.html')).read_text(encoding='utf-8')
        check(original in html and 'class="math ' in original, slug + ': incomplete embedded transcript')
        ids = set(re.findall(r'\bid="([^"]+)"', original))
        links = re.findall(r'href="#([^"]+)"', original)
        check(set(links) <= ids, slug + ': missing cross-reference target')
        check(not re.search(r'class="eq-number"[^>]*>[^<]+</span><span class="eq-number"', original),
              slug + ': stacked equation numbers')
        if slug == 'other-13':
            check(re.findall(r'<figcaption>Figure (\d+)\.', original) == ['1','2','3','4'],
                  slug + ': figure captions out of sequence')
            check('href="#sec:degree">3.2<' not in original and 'id="sec:degree">8.2 ' in original,
                  slug + ': incorrect degree subsection')
        if slug == 'other-05':
            check('<caption>Table A.1.' in original and 'href="#rank:rank:table">1<' not in original,
                  slug + ': incorrect appendix table reference')
    figures = {}
    for i, section in enumerate(guide['sections'], 1):
        for j, part in enumerate(section['parts'], 1):
            key = f'r{i}-{j}'
            note = config['x'].get(key, {})
            check(note.get('parent') == f'r{i}' and note.get('page') == part['page'] and note.get('detail'),
                  slug + ': missing or misplaced sidebar entry ' + key)
            check(note.get('viz') == part.get('viz'), slug + ': incorrect illustration at ' + key)
            if part.get('viz'):
                figures.setdefault(part['viz'], key)
    check('example' in figures and config['figures'] == figures, slug + ': invalid illustration menu')


def check_guide(p, urls):
    """Check that the Lean proof, the source, the guide and every interactive step belong to the same record."""
    pid, slug = p['id'], p['id'].lower()
    slots = p['slots']
    check([s['kind'] for s in slots] == ['lean','paper','explained'], pid + ': wrong research entries')
    lean, source, reader = slots
    check(lean['href'] == 'lean/#'+slug and p['leanSupplement'].startswith('https://'),
          pid + ': missing external Lean source')
    check(lean['meta'] == p['publication']['leanScope'], pid + ': inconsistent scope')
    check(reader['href'] == 'read/'+slug+'.html', pid + ': wrong reading copy')
    check(ORIGIN + '/' + reader['href'] in urls, pid + ': guide missing from sitemap')
    guide = json.loads((ROOT/'problems/guides'/(slug+'.json')).read_text(encoding='utf-8'))
    check(source['href'] == guide['href'] and source['title'] == guide['title'],
          pid + ': source and guide cover different papers')
    html = (ROOT/reader['href']).read_text(encoding='utf-8')
    config = json.loads(html.split('<script id="paper-data" type="application/json">',1)[1].split('</script>',1)[0])
    ids=list(config['x'])
    check(config['id']==slug and 'front' in ids, pid + ': missing explanation')
    check(all(item[2] in ids for item in config['glossary']), pid + ': glossary link')
    page_set = list(range(1, guide['pages']+1))
    bodies = [part for section in guide['sections'] for part in section['parts']]
    folios = [part['page'] for part in bodies]
    check(folios == sorted(folios) and sorted(set(folios)) == page_set, pid + ': source page missing or out of order')
    check(all(step.get('head') and step.get('say') for step in config['x'].values()), pid + ': empty annotation')
    check(guide['pdf'].startswith('https://'), pid + ': invalid PDF source')
    check(set(config['redirect'].values()) <= set(ids), pid + ': broken bookmark')
    check_native(slug, guide, html, config)
    check('papers/'+slug+'-viz.js?' in html and (ROOT/'assets/papers'/(slug+'-viz.js')).is_file(),
          pid + ': missing animations')
    check('papers/'+slug+'-demo.js?' in html and (ROOT/'assets/papers'/(slug+'-demo.js')).is_file(),
          pid + ': missing demo script')


def static_checks(problems, projects, six):
    with (ROOT / "problems/register.csv").open(encoding="utf-8", newline="") as f:
        register = list(csv.DictReader(f))
    main = [pid for pid,p in problems.items() if not p.get('crossListOf')]
    check([r["Problem"] for r in register] == main, "Register and generated problem list differ")
    for pid,p in problems.items():
        if p.get('crossListOf'):
            primary = problems[p['crossListOf']]
            for field in ('status','publication','history','cite','statement'):
                check(p[field] == primary[field], f"{pid}: conflicting {field} for cross-listing")
            check(p['videos']['problem'] != primary['videos']['problem'], f"{pid}: film repeated")
    pub = json.loads((ROOT / "problems/publication.json").read_text(encoding="utf-8"))
    check(pub.keys() == set(main), "Publication records and problem IDs differ")
    check(projects.keys() <= problems.keys(), "Orphan Lean project")
    paths = {"/problems/" + pid.lower() + ".html": pid for pid in [*six, *problems]}
    statuses = {"Solved": "solved", "Solved, with a gap in the proof": "solved", "Disproved": "disproved", "Open": "open",
                "Open · partial": "partial", "Announced": "pending", "Proof proposed": "pending"}
    for row in register:
        pid = row["Problem"]
        if pid not in problems:
            continue
        p = problems[pid]
        check(p["status"] == statuses.get(row["Mathematical status"]), f"{pid}: mathematical status differs")
        check(p["title"] == row["Guide title"], f"{pid}: title differs from the register")
        check(p["reviewed"] == row["Review date"], f"{pid}: review date differs from the register")
        check(p.get("publication") == pub.get(pid), f"{pid}: publication differs from source")
        status = p.get("leanStatus")
        check(status in {"full", "conditional", "progress", "external", "none"}, f"{pid}: bad Lean status")
        links = [s["href"] for s in p["slots"] if s["kind"] == "lean" and s.get("href")]
        check(bool(links or (status=="external" and p.get("leanSupplement"))) == (status != "none"), f"{pid}: Lean status and links disagree")
        if pid in projects:
            check(status == projects[pid]["status"], f"{pid}: Lean status differs from the project")
        elif status == "external" and p.get("leanSupplement"):
            check(not links, f"{pid}: external Lean tile differs from source")
        elif status != "none":
            check(status == "conditional", f"{pid}: no project for {status}")
        if p["status"] in {"solved", "disproved"}:
            check(p["cite"]["solutions"], f"{pid}: missing solution citation")
    sitemap = ET.parse(ROOT / "sitemap.xml")
    urls = [e.text for e in sitemap.iterfind(".//{*}loc")]
    # Every Lean project has a summary on the Lean page, copied from the source as it stands.
    summaries = subprocess.run([sys.executable, 'research/tools/lean_summaries.py', '--check'], cwd=ROOT, text=True, capture_output=True)
    check(summaries.returncode == 0, 'lean_summaries.py: ' + (summaries.stderr.strip().splitlines() or [''])[-1])
    guides = {f.stem for f in (ROOT/'problems/guides').glob('*.json')}
    # Readers written from their own source text have replaced these guides.
    guides -= {'other-14', 'other-17', 'other-18'} | {f.stem for f in (ROOT/'research/tools/originals').glob('*.txt')}
    # These licences allow no changes, so the pages must hold the papers exactly as published.
    from published_reader import EDITIONS, words
    for slug, edition in EDITIONS.items():
        page = (ROOT/f'read/{slug}.html').read_text(encoding='utf-8')
        paper = page.split('<div id="transcript">',1)[1].split('</article>',1)[0]
        check(words(paper) == words((ROOT/f'assets/papers/{slug}-text.html').read_text(encoding='utf-8')), edition['pid']+': the text of the paper has changed')
    for pid,project in projects.items():
        if project['status']!='external':continue
        if 'described' in project:   # known from a paper only
            check(project['browse'].startswith('https://') and project['described']['href'].startswith('https://'), pid+': invalid external source')
            continue
        directory=ROOT/'assets/lean/projects'
        manifest=json.loads((directory/(project['slug']+'.json')).read_text())
        files=manifest['files']
        check(len(files)==project['fileCount'] and project['headline'] in [f['path'] for f in files],
              pid+': invalid external source index')
        if project.get('bundle'):
            import gzip
            pack=json.loads(gzip.decompress((directory/(project['slug']+'.json.gz')).read_bytes()))
            check(all((len(f['range'])==2 and 0<=f['range'][0]<f['range'][1] and project.get('archiveDigest'))
                      if 'range' in f else sha256(pack[f['path']].encode()).hexdigest()==f['sha256']
                      for f in files),
                  pid+': source differs from pinned revision')
    check(guides == {p['id'].lower() for p in problems.values() if any(s.get('guide') for s in p['slots'])},
          'Guide sources and research entries differ')
    for p in problems.values():
        if p['id'].lower() in guides:
            check_guide(p, urls)
    check(len(urls) == len(set(urls)), "Duplicate sitemap entries")
    titles = set()
    for path in ["/", "/problems/", "/lean/", "/read/", "/publications/", *paths]:
        # These addresses only lead on to the first problem or paper, so they stay out of the sitemap.
        check((ORIGIN + path in urls) == (path not in ("/problems/", "/read/", "/publications/")), f"{path}: missing or needless sitemap entry")
        html = ROOT / path.lstrip("/")
        if path.endswith("/"):
            html /= "index.html"
        if not html.is_file():
            errors.append(f"{path}: page missing")
            continue
        doc = Document(path)
        doc.feed(html.read_text(encoding="utf-8"))
        check(doc.canonical == [ORIGIN + path], f"{path}: wrong or missing canonical URL")
        check(doc.title and doc.title not in titles and doc.description, f"{path}: check title and description")
        titles.add(doc.title)
        for link in doc.links:
            if PROBLEM.fullmatch(link):
                check(link in paths, f"{path}: unregistered link {link}")
        if path == "/problems/":
            check(paths.keys() <= doc.links, f"Static list missing {len(paths.keys() - doc.links)} links")
            tab = f"{next(iter(paths))}#list"
            check(f"window.firstProblem = '{tab}';" in (ROOT / "assets/library-nav.js").read_text(encoding="utf-8"),
                  f"library-nav.js: the Problems tab should open {tab}")
            check(f'location.replace("{tab}")' in html.read_text(encoding="utf-8"), f"/problems/ should lead to {tab}")
        if path in paths:
            pid = paths[path]
            check(pid.lower() in doc.title.lower(), f"{path}: title lacks identifier")
            # Explained papers and the examples of Simon's Six have their own tabs, and no tile or button here.
            # A problem with two solutions side by side links both readers in that comparison.
            own = [s for s in {**six, **problems}[pid]["slots"] if s["kind"] == "explained" and s["href"]]
            check({**six, **problems}[pid]["statement"].get("comparison") or not any("/" + s["href"] in doc.links for s in own if s["href"].startswith("read/")), f"{path}: links its explained paper")
            check("Try it yourself" not in doc.text and "Try the interactive" not in doc.text, f"{path}: shows an interactive example")
            check(pid.lower() in doc.text.lower() and len(doc.text.strip()) > 100, f"{path}: missing static content")


def check_papers(everything):
    """Every explained paper stands beside the list, once, and the tab opens the first one."""
    from paper_pages import first, papers, START
    from library_pages import ref
    tab = first(list(everything.values()))
    check(f"window.firstPaper = '{tab}';" in (ROOT / "assets/library-nav.js").read_text(encoding="utf-8"),
          f"library-nav.js: the Explained Papers tab should open {tab}")
    for page in ("read/index.html", "publications/index.html"):
        check(f'location.replace("{tab}")' in (ROOT / page).read_text(encoding="utf-8"), f"/{page} should lead to {tab}")
    names = ("library-nav.css", "library-nav.js", "list.css", "papers/page.css", "papers/frame.js", "papers/list.js", "papers/page.js", "workspace.js")
    for pid, p in everything.items():
        for href, _ in papers(p):
            text = (ROOT / href).read_text(encoding="utf-8")
            check(text.count(START) == (6 if len(papers(p)) < 2 else 7) and text.count('id="library-header"') == 1 and '<header class="top">' not in text, f"{href}: run build_site.py to frame it")
            check(f'data-problem="{pid.lower()}"' in text and text.count("<main ") == text.count("</main>") == 1, f"{href}: wrong frame")
            for name in names:
                check(f'"{ref(name)}"' in text, f"{href}: old version of {name}")
            check(text.index('</nav>\n</div>\n<script src="/assets/library-nav.js') < text.index('id="list-drawn"') < text.index('class="reader"'), f"{href}: the list should be drawn before the paper")
            for other, _ in papers(p):
                check(len(papers(p)) < 2 or f'<a href="/{other}"' in text, f"{href}: no way to {other}")


def check_six(six):
    """Simon's Six are open problems in the catalogue. They have no entry in the register."""
    from six_text import catalogue
    check(list(six.values()) == catalogue(), "Simon's Six differ from research/tools/six_text.py")
    listing = Document("/problems/")
    listing.feed((ROOT / "problems/index.html").read_text(encoding="utf-8"))
    for pid, p in six.items():
        for page in (ROOT / p["page"].strip("/"), ROOT / p["original"].strip("/") / "index.html"):
            check(page.is_file() and pid in page.read_text(encoding="utf-8"), f"{pid}: page missing")
        check(p["page"] in listing.links, f"Static list missing {pid}")
        check(p["status"] == "open" and not {"partial", "solution"} & p["videos"].keys(), f"{pid}: should be open, with no solution film")


def check_math(problems):
    """Exercise the bundled KaTeX directly, even when no browser is installed."""
    program = r"""
    const katex = require('./assets/katex/katex.min.js');
    const problems = JSON.parse(require('fs').readFileSync(0, 'utf8'));
    let total = 0, pictures = 0, frames = 0;
    for (const [id, problem] of Object.entries(problems)) {
      function render(value) {
        if (value && typeof value === 'object') return Object.values(value).forEach(render);
        if (typeof value !== 'string') return;
        for (const m of value.matchAll(/(\$\$?)([\s\S]+?)\1/g)) {
          try {
            katex.renderToString(m[2], {throwOnError: true, strict: 'ignore', displayMode: m[1] === '$$'});
            total++;
          } catch (error) {
            console.error(id, error.message);
            process.exitCode = 1;
          }
        }
      }
      render(problem.statement);
      render(problem.lean);
      if (problem.slots.some(s => s.guide)) {
        const guide = JSON.parse(require('fs').readFileSync('problems/guides/'+id.toLowerCase()+'.json','utf8'));
        render(guide);
        // Pictures for the sentence notes use the toolbox of written.js, which needs a page. Only the guide's own scenes are drawn here.
        const any = new Proxy(function () {}, {get: (o, k) => k === Symbol.toPrimitive ? () => '' : any, apply: () => any, construct: () => any});
        global.W = global.document = any;
        global.window = {W};
        require('./assets/papers/'+id.toLowerCase()+'-viz.js');
        const scenes = window.paperScenes;
        const used = new Set(guide.sections.flatMap(s=>s.parts.map(p=>p.viz)).filter(v=>v && v!=='example'));
        const check = (ok, why) => { if(!ok) throw Error(id+' '+why) };
        check(used.size === Object.keys(scenes).length, 'figure count mismatch');
        for (const key of used) {
          const scene = scenes[key];
          check(scene && scene.title && Number.isInteger(scene.last) && scene.last>0,key+' missing or empty');
          pictures++;
          for(let i=0; i<=scene.last; i++) {
            let elements = 0;
            const draw=(...args)=>{
              elements++;
              check(args.every(v=>v!==undefined && (typeof v!=='number'||Number.isFinite(v)) &&
                !/NaN|undefined|Infinity/.test(String(v))),key+' invalid drawing argument '+i);
            };
            const caption=scene.draw(i,{line:draw,arrow:draw,circle:draw,text:draw,rect:draw,path:draw});
            check(elements && caption && !/NaN|undefined|Infinity/.test(caption),key+' bad frame '+i);
            frames++;
          }
        }
        for (const [term] of guide.gloss) {
          katex.renderToString(term,{throwOnError:true,strict:'ignore'});
          total++;
        }
      }
    }
    console.log(total, 'formulae rendered,', pictures, 'animations and', frames, 'frames checked');
    if (!total) process.exitCode = 1;
    """
    result = subprocess.run(["node", "-e", program], cwd=ROOT, input=json.dumps(problems), text=True)
    check(result.returncode == 0, "KaTeX rendering failed")


class QuietHandler(SimpleHTTPRequestHandler):
    def log_message(self, *args):
        pass


def browser_checks(problems, everything, executable):
    from playwright.sync_api import sync_playwright

    with ThreadingHTTPServer(("127.0.0.1", 0), partial(QuietHandler, directory=str(ROOT))) as server, sync_playwright() as pw:
        threading.Thread(target=server.serve_forever, daemon=True).start()
        base = f"http://127.0.0.1:{server.server_port}"
        browser = pw.chromium.launch(executable_path=executable)
        try:
            for width in (390, 1366):
                page = browser.new_page(viewport={"width": width, "height": 860}, reduced_motion="reduce")
                page.set_default_timeout(7000)
                page.on("pageerror", lambda e: errors.append(f"{page.url}: {e}"))
                page.route("**/*", lambda r: r.continue_() if r.request.url.startswith(base + "/")
                           and r.request.resource_type != "media" else r.abort())
                for path in ["/", "/lean/", *[f"/problems/{pid.lower()}.html" for pid in problems]]:
                    response = page.goto(base + path)
                    check(response and response.ok, f"{path}: load failure")
                    page.evaluate("() => document.fonts.ready.then(() => true)")
                    extra = page.evaluate("document.documentElement.scrollWidth - innerWidth")
                    check(extra <= 1, f"{path} at {width}px: horizontal overflow of {extra}px")
                    if PROBLEM.fullmatch(path):
                        check(page.locator(".slot .k").all_text_contents()==["Research source"], f"{path}: the Research section should have one tile")
                        check(not page.locator(".slot.off a").count(), f"{path}: unavailable tile is clickable")
                        check(page.locator(".problem-box .stmt").count(), f"{path}: statement missing")
                        check(page.locator(".problem-box .katex").count(), f"{path}: formulae not typeset")
                        check(not page.locator(".katex-error").count(), f"{path}: KaTeX error")
                test_list(page, everything, base)
                test_lean(page, everything, base)
                test_papers(page, everything, base)
                page.close()
        finally:
            browser.close()
            server.shutdown()


def test_list(page, problems, base):
    """The Problems tab and the old catalogue address open the first problem beside the list, on a phone too."""
    first = next(iter(problems.values()))
    rows = page.locator("#tree .items .navlink")
    def opens(address, chosen):
        page.goto("about:blank")
        page.goto(base + address)
        page.locator("#nav").wait_for(state="visible")
        check(page.url.split("?")[0] == base + chosen[0]["page"], f"{address}: opened {page.url}")
        check(page.locator(".hero h1").inner_text() == chosen[0]["title"], f"{address}: wrong problem on screen")
        check(rows.count() == len(chosen), f"{address}: {rows.count()} of {len(chosen)} problems listed")
    everything = list(problems.values())
    opens("/problems/", everything)
    opens(first["page"] + "#list", everything)
    for pid in problems:
        for query in (pid, pid.lower().replace("-", " ")):
            page.locator("#q").fill(query)
            check(rows.count() == 1 and rows.first.get_attribute("href") == problems[pid]["page"], f"Identifier search failed for {query}")
    opens("/problems/?status=unresolved", [p for p in everything if p["status"] in ("open", "partial")])
    opens("/problems/?status=resolved", [p for p in everything if p["status"] in ("solved", "disproved")])
    opens("/problems/?set=stanley", [p for p in everything if p["set"] == "stanley"])


def test_lean(page, problems, base):
    """Every problem opens on the Lean page, with its proof or a plain note that there is none."""
    page.goto("about:blank")
    page.goto(base + "/lean/")
    page.locator("#nav").wait_for(state="visible")
    check(page.locator("#tree .items .navlink").count() == len(problems), "/lean/: not every problem is listed")
    check(page.locator(".crumbs .mono").inner_text() == "OPAC-001", "/lean/: opened another problem first")
    for pid, p in problems.items():
        page.evaluate("id => { location.hash = id }", pid.lower())
        page.locator(f'.crumbs .mono:text-is("{pid}")').wait_for()
        check(page.locator("#proved, #waiting").get_attribute("id") == ("waiting" if p["leanStatus"] == "none" else "proved"), f"/lean/#{pid.lower()}: wrong view")
        check(not page.locator(".katex-error").count(), f"/lean/#{pid.lower()}: KaTeX error")
        extra = page.evaluate("document.documentElement.scrollWidth - innerWidth")
        check(extra <= 1, f"/lean/#{pid.lower()}: horizontal overflow of {extra}px")


def test_papers(page, problems, base):
    """The tab opens the first paper beside the list, and a problem without a paper says so."""
    from paper_pages import first, papers
    tab = first(list(problems.values()))
    for address in ("/read/", "/publications/", tab):
        page.goto("about:blank")
        page.goto(base + address)
        page.locator("#nav").wait_for(state="visible")
        check(page.url == base + tab.split("#")[0], f"{address}: opened {page.url}")
        check(page.locator("#tree .items .navlink").count() == len(problems), f"{address}: not every problem is listed")
    for pid, p in problems.items():
        for href, _ in papers(p):
            page.goto(f"{base}/{href}")
            page.locator("#start:enabled").wait_for()
            check(page.locator("#index-toggle").count() == 1 and page.locator("#library-header").count() == 1, f"/{href}: wrong frame")
            extra = page.evaluate("document.documentElement.scrollWidth - innerWidth")
            check(extra <= 1, f"/{href}: horizontal overflow of {extra}px")
        if not papers(p):
            page.goto(f"{base}/read/#{pid.lower()}")
            page.locator(f'.crumbs .mono:text-is("{pid}")').wait_for()
            check(page.locator("#waiting").count() == 1, f"/read/#{pid.lower()}: note missing")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--browser", action="store_true")
    parser.add_argument("--math", action="store_true", help="Test formulae with Node.js and bundled KaTeX")
    parser.add_argument("--chromium", help="System Chromium executable (implies --browser)")
    args = parser.parse_args()
    problems = data("assets/problems.js", "PROBLEMS")
    projects = data("assets/lean/catalog.js", "LEAN_CATALOG")
    distinct = [p for p in problems.values() if not p.get("crossListOf")]
    print(f"{len(distinct)} problems in {len(problems)} listings", dict(Counter(p["status"] for p in distinct)))
    print(f"{len(projects)} projects", dict(Counter(p["status"] for p in projects.values())))
    everything = problems
    six = {pid: p for pid, p in problems.items() if p["set"] == "six"}
    problems = {pid: p for pid, p in problems.items() if pid not in six}
    check(list(everything)[:6] == list(six), "Simon's Six should come first")
    static_checks(problems, projects, six)
    check_six(six)
    check_papers(everything)
    if args.math:
        summaries = json.loads((ROOT/'assets/lean/summaries.js').read_text(encoding='utf-8').split('=', 1)[1].strip().rstrip(';'))
        math = ('setup', 'maths', 'proved', 'assumed', 'outside')
        check_math({pid: {**p, 'lean': [summaries.get(pid.lower(), {}).get(k) for k in math]} for pid, p in everything.items()})
    if not errors and (args.browser or args.chromium):
        browser_checks(problems, everything, args.chromium)
    if errors:
        raise SystemExit("\n".join(errors))
    print("Library checks passed" + (" (including Chromium)" if args.browser or args.chromium else " (static)"))
