#!/usr/bin/env python3
"""Refresh published verification evidence from this repository's Lean proofs workflow.

    python3 research/tools/verify_lean.py                 # newest successful main push
    python3 research/tools/verify_lean.py 50571917616     # a specific successful run
    python3 research/tools/verify_lean.py --check         # offline, check saved evidence

Requires Python 3.10+ and, for a refresh, a full clone and gh with read access to Actions logs.
This never triggers builds or writes to GitHub. It publishes only matched reports
and repository metadata, never arbitrary log text. A failed refresh leaves the
existing evidence intact. For reproducibility refresh before logs expire.
"""
import argparse
import hashlib
import json
import re
import subprocess
from functools import lru_cache
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
CATALOG = ROOT / "assets/lean/catalog.js"
JS = ROOT / "assets/lean/evidence.js"
REPO = 'SimonRJ/simonrj.github.io'
LEAN = re.compile(r'(^|/)(lakefile\.toml|lakefile\.lean|lake-manifest\.json|lean-toolchain|[^/]+\.lean)$')
ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}
BEGIN, END = '/* verification-data */', '/* end-verification-data */'
REPORT = re.compile(r"^'([\w.']+)' (?:depends on axioms: \[([\w., ]*)\]|does not depend on any axioms)$")


def require(condition, why):
    if not condition:
        raise ValueError(why)


def api(path, raw=False):
    out = subprocess.check_output(['gh', 'api', '--hostname', 'github.com', 'repos/' + REPO + '/' + path])
    return out.decode('utf-8', errors='replace') if raw else json.loads(out)


@lru_cache(maxsize=None)
def source(commit, root):
    """One hash for the Lean files and build settings of a project at a commit."""
    out = subprocess.check_output(['git', '-C', str(ROOT), 'ls-tree', '-r', '-z', commit + ':' + root], text=True)
    files = [line for line in out.split('\0') if line and LEAN.search(line.split('\t', 1)[1])]
    require(files, f'No Lean files in {root} at {commit}')
    return hashlib.sha1('\n'.join(sorted(files)).encode()).hexdigest()


def projects():
    catalog = json.loads(CATALOG.read_text(encoding='utf-8').split('window.LEAN_CATALOG = ', 1)[1].strip().rstrip(';'))
    # opac-001 is too heavy for this workflow. Its record is in evidence.js itself.
    return {p['slug']: p for p in catalog if p['repo'] == REPO and p['slug'] != 'opac-001'}


def extract(log, p):
    lines = [re.sub(r'^\S+Z ', '', line) for line in log.splitlines()]
    # Lean breaks a report with a long name into several lines. Join them again.
    joined = []
    for line in lines:
        if joined and re.search(r"' depends on axioms: \[[^\]]*,$", joined[-1]):
            joined[-1] += ' ' + line.strip()
        else:
            joined.append(line)
    lines = joined
    if p['slug'] == 'opac-016':
        # This project invokes a different checker. The job prints a summary
        # and the final theorem's dependencies. The original log is archived.
        pat = re.compile(r"^Axiom reports in this build: (\d+) \(reference lean.log: (\d+)\)$")
        n, total = next(m.groups() for line in reversed(lines) if (m := pat.match(line)))
        require(n == total and int(n) > 0, 'Incomplete OPAC-016 build')
        entry = "CoreStep.allTypesBlocks depends on ['Classical.choice', 'Quot.sound', 'propext']"
        require(entry in lines and 'OK: build succeeded, no sorry, only standard axioms.' in lines,
                'Unrecognised OPAC-016 checker output')
        return {'count': int(n), 'summary': entry}
    # The last N reports come from the explicit axiom audit after lake build.
    summary = re.compile(r'^(\d+) axiom reports, (\d+) expected$')
    at, n, expected = next((idx, int(m[1]), int(m[2])) for idx, line in reversed(list(enumerate(lines)))
                           if (m := summary.match(line)))
    require(n == expected and n > 0, 'Incomplete axiom check')
    reports = [line for line in lines[:at] if REPORT.fullmatch(line)][-n:]
    return {'count': n, 'output': reports}


def validate(data, cat):
    require(set(data['projects']) == set(cat), 'Rebuild verification data for the current catalogue')
    require(re.fullmatch('[0-9a-f]{40}', data['commit']), 'Missing Actions commit')
    for slug, p in cat.items():
        q = data['projects'][slug]
        require(p['commit'] == q['viewer'] and p['root'] == q['root'], slug + ' viewer source changed')
        require(re.fullmatch('[0-9a-f]{40}', q['tree']) and q['job'] and q['completed'], slug + ' attribution missing')
        require(q.get('dependsOn') == p.get('dependsOn'), slug + ' dependency changed')
        if slug == 'opac-016':
            require(q['count'] > 0 and q['summary'].startswith('CoreStep.allTypesBlocks depends on '),
                    'Missing OPAC-016 summary')
            continue
        require(len(q['output']) == q['count'] == len(p['mains']) > 0, slug + ' report count mismatch')
        for line, target in zip(q['output'], p['mains']):
            m = REPORT.fullmatch(line)
            require(m and (m[1] == target['name'] or m[1].endswith('.' + target['name'])),
                    slug + ' theorem changed: ' + target['name'])
            deps = {x.strip() for x in (m[2] or '').split(',') if x.strip()}
            require(deps <= ALLOWED, slug + ' extra axiom')
        if slug in ('stanley-22', 'opac-038', 'other-03', 'other-04', 'other-20'):
            require(q['replay'].endswith('PASS. All listed safe declarations replayed. No project axiom or sorryAx.'),
                    slug + ' replay evidence changed')


def snapshot(run, jobs, cat):
    require(run['path'] == '.github/workflows/lean.yml' and run['event'] == 'push'
            and run['head_branch'] == 'main' and run['head_repository']['full_name'].lower() == REPO.lower()
            and run['conclusion'] == 'success', 'Expected successful proof workflow on main')
    sha = run['head_sha']
    subprocess.check_call(['git', '-C', str(ROOT), 'cat-file', '-e', sha + '^{commit}'])
    data = {'run': run['id'], 'commit': sha, 'projects': {}}
    for slug, p in cat.items():
        job, = [j for j in jobs if j['name'] == slug]
        require(job['head_sha'] == sha and job['run_id'] == run['id'] and job['conclusion'] == 'success',
                slug + ' job did not succeed')
        passed = {s['name'] for s in job['steps'] if s['conclusion'] == 'success'}
        required = {'Build and check the axiom report'} if slug == 'opac-016' else {'Build', 'Check the axiom report'}
        require(required <= passed, slug + ' missing check step')
        used = [p]
        while used[-1].get('dependsOn'):
            last = used[-1]
            used.append({'root': last['dependsRoot']} if last.get('dependsRoot') else cat[last['dependsOn'].lower()])
        for d in used:
            require(source(p['commit'], d['root']) == source(sha, d['root']), slug + ': different source in ' + d['root'])
        q = {'job': job['id'], 'completed': job['completed_at'], 'viewer': p['commit'], 'root': p['root'],
             'tree': source(sha, p['root'])}
        if p.get('dependsOn'):
            q['dependsOn'] = p['dependsOn']
            if p.get('dependsRoot'):  # this project has no record of its own here
                q['dependsTree'] = source(sha, p['dependsRoot'])
        q.update(extract(api(f"actions/jobs/{job['id']}/logs", True), p))
        if slug in ('stanley-22', 'opac-038', 'other-03', 'other-04', 'other-20'):
            import base64
            payload = api(f"contents/{p['root']}/kernel-replay.txt?ref={sha}")
            q['replay'] = base64.b64decode(payload['content']).decode('utf-8').strip()
        data['projects'][slug] = q
    validate(data, cat)
    return data


def save(data):
    before, _, after = JS.read_text(encoding='utf-8').partition(BEGIN)
    _, marker, rest = after.partition(END)
    require(marker, 'Cannot find JS data section')
    JS.write_text(before + BEGIN + '\n' + json.dumps(data, indent=2, ensure_ascii=False) +
                  '\n' + END + rest, encoding='utf-8')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('run', nargs='?', type=int)
    parser.add_argument('--check', action='store_true')
    args = parser.parse_args()
    cat = projects()
    if args.check:
        saved = JS.read_text(encoding='utf-8').split(BEGIN)[1].split(END)[0]
        data = json.loads(saved)
        validate(data, cat)
    else:
        run_id = args.run or api('actions/workflows/lean.yml/runs?branch=main&event=push&status=success&per_page=1')['workflow_runs'][0]['id']
        run = api(f'actions/runs/{run_id}')
        jobs = api(f'actions/runs/{run_id}/jobs?per_page=100')['jobs']
        data = snapshot(run, jobs, cat)
        save(data)
    print(f"Evidence for {len(cat)} hosted projects from Actions run {data['run']}")


if __name__ == '__main__':
    main()
