#!/usr/bin/env python3
"""Build the data for the Lean viewer (lean/index.html).

Usage: python3 research/tools/build_lean_viewer.py

Commit changes to a Lean project first. Every project in
research/tools/lean_projects.json is a folder of this repository
("root"), which the viewer reads in place. For each project this script:

* finds the last commit that changed its Lean files or build settings;
* writes lean/zips/<slug>-<commit>.zip, the project with the projects it
  uses, for people who want to check it on their own computer;
* lists the files, their line counts and SHA-256 hashes, the theorems
  named in the project's axiom-check file and where they are, and a scan
  for `sorry`, `admit` and new `axiom` declarations;
* writes the list of projects to assets/lean/catalog.js and each
  project's file list to assets/lean/projects/<slug>.json.

Nothing here runs Lean. The viewer quotes the files; it never rewrites them.
"""
import hashlib, json, os, re, subprocess, zipfile

HERE = os.path.dirname(os.path.abspath(__file__))
SITE = os.path.normpath(os.path.join(HERE, '..', '..'))
REPO = 'SimonRJ/simonrj.github.io'
EXTRA = ('GUIDE.md', 'lakefile.toml', 'lakefile.lean', 'lean-toolchain', 'lake-manifest.json', 'LICENSE')


def git(cwd, *args):
    return subprocess.check_output(['git', '-C', cwd] + list(args), text=True).strip()


def strip_comments(src):
    out, i, depth, n = [], 0, 0, len(src)
    while i < n:
        if src.startswith('/-', i):
            depth += 1; i += 2; continue
        if depth and src.startswith('-/', i):
            depth -= 1; i += 2; continue
        if depth:
            out.append('\n' if src[i] == '\n' else ' '); i += 1; continue
        if src.startswith('--', i):
            j = src.find('\n', i)
            i = n if j < 0 else j
            continue
        if src[i] == '"':
            j = i + 1
            while j < n and src[j] != '"':
                j += 2 if src[j] == '\\' else 1
            out.append(' ' * (j + 1 - i)); i = j + 1; continue
        out.append(src[i]); i += 1
    return ''.join(out)


def scan(code):
    c = strip_comments(code)
    return {
        'sorry': len(re.findall(r'(?<![\w.])sorry(?![\w])', c)),
        'admit': len(re.findall(r'(?<![\w.])admit(?![\w])', c)),
        'axiom': len(re.findall(r'^\s*(?:private\s+|protected\s+)?axiom\s', c, re.M)),
        'native_decide': len(re.findall(r'native_decide', c)),
        'theorems': len(re.findall(r'^\s*(?:@\[[^\]]*\]\s*)?(?:private\s+|protected\s+)?(?:theorem|lemma)\s', c, re.M)),
        'defs': len(re.findall(r'^\s*(?:@\[[^\]]*\]\s*)?(?:private\s+|protected\s+|noncomputable\s+)*(?:def|abbrev|structure|inductive|class|instance)\s', c, re.M)),
    }


def lean_files(root):
    found = []
    for dp, dn, fn in os.walk(root):
        dn[:] = sorted(d for d in dn if not d.startswith('.'))
        for f in sorted(fn):
            if f.endswith('.lean'):
                found.append(os.path.relpath(os.path.join(dp, f), root).replace(os.sep, '/'))
    return found


def problem_folder(root):
    """research/other-01/lean -> research/other-01"""
    return '/'.join(root.split('/')[:2])


def nearest(root, name):
    """A project in a subfolder uses the guide and the licence of its problem's folder when it has none."""
    for folder in (root, problem_folder(root)):
        if os.path.isfile(os.path.join(SITE, folder, name)):
            return folder + '/' + name
    return None


def project_files(root):
    """The .lean files and build files of a project, as (path in project, file)."""
    out = [(rel, os.path.join(SITE, root, rel)) for rel in lean_files(os.path.join(SITE, root))]
    for x in EXTRA:
        f = nearest(root, x) if x in ('GUIDE.md', 'LICENSE') else root + '/' + x
        if f and os.path.isfile(os.path.join(SITE, f)):
            out.append((x, os.path.join(SITE, f)))
    return out


def last_change(root):
    """The last commit that changed the Lean files or the build settings under root."""
    return git(SITE, 'log', '-1', '--format=%H', '--', *(f':(glob){root}/**/{x}' for x in
               ('*.lean', 'lakefile.toml', 'lake-manifest.json', 'lean-toolchain')))


def add(z, name, src):
    """The same files always make the same zip."""
    info = zipfile.ZipInfo(name, (1980, 1, 1, 0, 0, 0))
    info.external_attr = 0o644 << 16
    z.writestr(info, open(src, 'rb').read(), zipfile.ZIP_DEFLATED)


def find_decl(files_text, full):
    """Find where the declaration named in `#print axioms full` is written.

    A name such as `OPAC038.disproof` may be declared as `theorem disproof`
    inside `namespace OPAC038`, or as `theorem Charts.disproof` somewhere
    else; prefer the declaration whose written name plus namespaces gives
    the full name exactly."""
    parts = full.split('.')
    hits = []
    for k in range(1, len(parts) + 1):
        written = '.'.join(parts[-k:])
        pat = re.compile(r'^[ \t]*(?:@\[[^\]]*\][ \t]*)?(?:private[ \t]+|protected[ \t]+|noncomputable[ \t]+)*(?:theorem|lemma|def|abbrev)[ \t]+' + re.escape(written) + r'(?![\w.\'])', re.M)
        prefix = parts[:-k]
        for path, text in files_text.items():
            for m in pat.finditer(text):
                before = text[:m.start()]
                opened = re.findall(r'^namespace[ \t]+([\w.]+)', before, re.M)
                ns = '.'.join(opened).split('.') if opened else []
                exact = ns[-len(prefix):] == prefix if prefix else True
                hits.append((0 if exact else 1, k, path, text.count('\n', 0, m.start()) + 1))
    if not hits:
        return None
    hits.sort()
    return {'file': hits[0][2], 'line': hits[0][3]}


def main():
    cfg = json.load(open(os.path.join(HERE, 'lean_projects.json'), encoding='utf-8'))
    by_id = {p['id']: p for p in cfg['projects']}
    ptxt = open(os.path.join(SITE, 'assets', 'problems.js'), encoding='utf-8').read()
    problems = {q['id']: q for q in json.loads(ptxt[ptxt.index('['):ptxt.rindex(']') + 1])}
    out = []
    zips_dir = os.path.join(SITE, 'lean', 'zips')
    for p in cfg['projects']:
        slug = p['id'].lower()
        root = os.path.join(SITE, p['root'])
        commit = last_change(p['root'])
        q = problems.get(p['id'], {})
        e = {**p, 'repo': REPO, 'slug': slug, 'title': q.get('title', ''), 'problemStatus': q.get('label', ''),
             'repoUrl': f'https://github.com/{REPO}/tree/main/{problem_folder(p["root"])}',
             'browse': f'https://github.com/{REPO}/tree/{commit}/{p["root"]}',
             'base': '../' + p['root'] + '/'}
        guide = nearest(p['root'], 'GUIDE.md')
        if guide != p['root'] + '/GUIDE.md':
            e['notes'] = os.path.relpath(guide, p['root'])
        e['commit'] = commit
        files, texts, total = [], {}, {'sorry': 0, 'admit': 0, 'axiom': 0, 'native_decide': 0, 'theorems': 0, 'defs': 0}
        for rel in lean_files(root):
            raw = open(os.path.join(root, rel), 'rb').read()
            text = raw.decode('utf-8')
            texts[rel] = text
            s = scan(text)
            for k in total:
                total[k] += s[k]
            files.append({'path': rel, 'lines': text.count('\n') + (0 if text.endswith('\n') else 1),
                          'sha256': hashlib.sha256(raw).hexdigest(), 'theorems': s['theorems'], 'defs': s['defs'],
                          'flags': {k: s[k] for k in ('sorry', 'admit', 'axiom') if s[k]}})
        e['files'] = files
        e['scan'] = total
        tc = os.path.join(root, 'lean-toolchain')
        e['toolchain'] = open(tc).read().strip() if os.path.isfile(tc) else ''
        man = os.path.join(root, 'lake-manifest.json')
        e['mathlib'] = ''
        if os.path.isfile(man):
            for pk in json.load(open(man)).get('packages', []):
                if pk.get('name') == 'mathlib':
                    e['mathlib'] = pk.get('inputRev') or pk.get('rev', '')[:12]
        e['usesMathlib'] = any(re.search(r'^\s*(?:public\s+)?import\s+Mathlib', t, re.M) for t in texts.values()) or 'dependsRoot' in p
        mains = []
        chk = p.get('check')
        if chk and chk in texts:
            for m in re.finditer(r'^#print\s+axioms\s+([\w.\']+)', texts[chk], re.M):
                loc = find_decl(texts, m.group(1))
                mains.append({'name': m.group(1), **(loc or {})})
        e['mains'] = mains
        # zip of the project at this commit
        zname = slug + '-' + commit[:7] + '.zip'
        zpath = os.path.join(zips_dir, zname)
        for old in os.listdir(zips_dir):
            if old.startswith(slug + '-') and old != zname:
                os.remove(os.path.join(zips_dir, old))
        with zipfile.ZipFile(zpath, 'w') as z:
            # A project that imports another (research/opac-021 -> ../opac-022) gets it in the
            # same zip. The folders lie as they do in research/, so it builds after unzipping.
            dep = p
            while dep:
                for rel, src in project_files(dep['root']):
                    add(z, dep['root'].removeprefix('research/') + '/' + rel, src)
                # OPAC-018 is Alex Chengyu Li's archive, not one of our projects, so OPAC-019 names its folder.
                dep = {'root': dep['dependsRoot']} if dep.get('dependsRoot') else by_id.get(dep.get('dependsOn'))
        e['zip'] = 'zips/' + zname
        e['zipBytes'] = os.path.getsize(zpath)
        out.append(e)
    pdir = os.path.join(SITE, 'assets', 'lean', 'projects')
    os.makedirs(pdir, exist_ok=True)
    for e in out:
        json.dump({'id': e['id'], 'files': e['files']}, open(os.path.join(pdir, e['slug'] + '.json'), 'w', encoding='utf-8'), ensure_ascii=False, separators=(',', ':'))
        e['fileCount'] = len(e['files'])
        e['lineCount'] = sum(f['lines'] for f in e['files'])
        e['flagged'] = [dict(path=f['path'], **f['flags']) for f in e['files'] if f['flags']]
    index = [{k: v for k, v in e.items() if k != 'files'} for e in out]
    for external in json.load(open(os.path.join(HERE,'external_lean.json'),encoding='utf-8')):
        if 'described' in external:   # known from a paper only, so there is no list of its files
            index.append(external)
            continue
        manifest = json.load(open(os.path.join(pdir,external['slug']+'.json'),encoding='utf-8'))
        assert manifest['id']==external['id'] and external['headline'] in [f['path'] for f in manifest['files']]
        index.append(external)
    js = '// Built by research/tools/build_lean_viewer.py from research/tools/lean_projects.json. Do not edit by hand.\nwindow.LEAN_CATALOG = ' + json.dumps(index, ensure_ascii=False, indent=0) + ';\n'
    os.makedirs(os.path.join(SITE, 'assets', 'lean'), exist_ok=True)
    open(os.path.join(SITE, 'assets', 'lean', 'catalog.js'), 'w', encoding='utf-8').write(js)
    for e in out:
        print(e['id'], e['commit'][:7], e['fileCount'], 'files', e['scan'], [m.get('file') for m in e['mains']][:3], e.get('zipBytes'))


if __name__ == '__main__':
    main()
