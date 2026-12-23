"""Build the full-text readers added after the December 2026 licence review.

Notes live in research/tools/annotations/<slug>.txt, one per line:
label | kind | heading | explanation | why it is here | picture
Labels are the paper's own numbers. "pf Lemma 2.1" is a proof, "§3.1" a section.
A label starting with ~ marks the passage that contains those exact words, with
formulas written as $TeX$.
OPAC-005, OPAC-008, Other-15 and Other-16 load their pinned arXiv HTML. The other
papers are stored in assets/papers/<text>-text.html, taken from the published
LaTeX or PDF of the version named below.
"""
from html import escape
from pathlib import Path
import json, re

ROOT = Path(__file__).resolve().parents[2]
BY = 'https://creativecommons.org/licenses/'
CHANGES = 'Changes: the paper is set as a web page, so line breaks and page breaks differ. The explanations, pictures and activities are by this library, not by the authors.'
EDITIONS = {
 'opac-005': dict(by='Huan Xiong', src='arXiv 2610.28186v1', abs='https://arxiv.org/abs/2610.28186v1', html='https://arxiv.org/html/2610.28186v1', lic='CC BY 4.0', url=BY+'by/4.0/',
   keys=['checker','residue','divide5','nine','bars'], status='This is a preprint and has not been peer reviewed.'),
 'opac-008': dict(by='Huan Xiong', src='arXiv 2610.28780v1', abs='https://arxiv.org/abs/2610.28780v1', html='https://arxiv.org/html/2610.28780v1', lic='CC BY 4.0', url=BY+'by/4.0/',
   keys=['unlock','gr37','cancel','shape'], status='This is a preprint and has not been peer reviewed.'),
 'other-13': dict(by='OpenAI', src='OpenAI preprint, 24 November 2026', abs='https://github.com/openai/math/tree/main/preprints/An-exponential-bound-for-sunflowers-November-24-2026', html='', lic='Apache License 2.0', url='/rights/openai-LICENSE.txt',
   status='The source repository describes its manuscripts as raw research data, some of which may contain errors. This one has not been peer reviewed.'),
 'other-15': dict(by='Karl Grill and Daniel Linzmayer', src='arXiv 2403.05674v3', abs='https://arxiv.org/abs/2403.05674v3', html='https://arxiv.org/html/2403.05674v3', lic='CC BY-SA 4.0', url=BY+'by-sa/4.0/',
   status='This annotated edition, including the library’s notes and pictures on this page, is also released under CC BY-SA 4.0.'),
 'other-16': dict(by='Lennart Van Hirtum, Patrick De Causmaecker, Jens Goemaere, Tobias Kenter, Heinrich Riebler, Michael Lass and Christian Plessl', src='arXiv 2304.03039v3', abs='https://arxiv.org/abs/2304.03039v3', html='https://arxiv.org/html/2304.03039v3', lic='CC BY-NC-SA 4.0', url=BY+'by-nc-sa/4.0/',
   status='This annotated edition, including the library’s notes and pictures on this page, is also released under CC BY-NC-SA 4.0 for non-commercial use. A later version appeared in <a href="https://doi.org/10.1145/3674147" rel="noopener">ACM Transactions on Reconfigurable Technology and Systems</a>.'),
 'opac-017b': dict(by='Ron M. Adin, Pál Hegedüs and Yuval Roichman', src='Algebraic Combinatorics 6 (2023), 1557–1591', abs='https://doi.org/10.5802/alco.323', lic='CC BY 4.0', url=BY+'by/4.0/', text='opac-017b', keys=['rotate','pairup','bars','shape']),
 'opac-018': dict(by='Alex Chengyu Li', src='Zenodo, version 1.1.0', abs='https://doi.org/10.5281/zenodo.22837660', lic='CC BY 4.0', url=BY+'by/4.0/', text='opac-018',
   keys=['shadow'], status='This is a preprint and has not been peer reviewed. Its proof has been checked in Lean.',
   heading='How large can a root polytope’s shadow be?', kicker='Geometry · Solved', title='A Classification-Free Proof of the Root-Polytope Projection Theorem',
   lead='Shine a light straight onto a flat slice through a very symmetric shape. The shadow can stick out past the smaller shape inside the slice, but never by a factor of two.',
   outcome='One proof covers every root system, with no list of cases.', visual=True),
 'opac-031': dict(by='Brendon Rhoades and Andrew Timothy Wilson', src='Forum of Mathematics, Pi 12 (2024), e16', abs='https://doi.org/10.1017/fmp.2024.14', lic='CC BY 4.0', url=BY+'by/4.0/', text='opac-031', keys=['bell','stairs','swap','matrix']),
 'opac-033': dict(by='Tucker J. Ervin and Blake Jackson', src='Algebraic Combinatorics 7 (2024), 853–860', abs='https://doi.org/10.5802/alco.352', lic='CC BY 4.0', url=BY+'by/4.0/', text='opac-033', keys=['quiver','peel','cycle']),
 'opac-034': dict(by='Tucker J. Ervin and Blake Jackson', src='Algebraic Combinatorics 7 (2024), 853–860', abs='https://doi.org/10.5802/alco.352', lic='CC BY 4.0', url=BY+'by/4.0/', text='opac-033', keys=['peel','quiver','cycle']),
 'opac-035': dict(by='Tucker J. Ervin and Blake Jackson', src='Algebraic Combinatorics 7 (2024), 853–860', abs='https://doi.org/10.5802/alco.352', lic='CC BY 4.0', url=BY+'by/4.0/', text='opac-033', keys=['quiver','peel','cycle']),
 'stanley-05': dict(by='Joseph Doolittle and Bennet Goeckner', src='Combinatorial Theory 1 (2021), #13', abs='https://doi.org/10.5070/C61055379', lic='CC BY 4.0', url=BY+'by/4.0/', text='stanley-05', keys=['interval','faces','factor']),
 'stanley-18': dict(by='Nathan R. T. Lesnevich', src='Algebraic Combinatorics 7 (2024), 137–157', abs='https://doi.org/10.5802/alco.331', lic='CC BY 4.0', url=BY+'by/4.0/', text='stanley-18', keys=['hooks','hess','matrix']),
}


def notes(slug):
    out = {}
    for line in (ROOT/'research/tools/annotations'/(slug+'.txt')).read_text().splitlines():
        if not line.strip() or line.startswith('#'):
            continue
        row = [x.strip() for x in line.split('|')] + ['']*6
        label, kind, head, say, why, viz = row[:6]
        if not (label and kind and head and say) or label in out:
            raise ValueError(slug+': '+line[:80])
        out[label] = {k: v for k, v in dict(kind=kind, head=head, say=say, why=why, viz=viz).items() if v}
    # The graduate-level layer, kept in its own file.
    here = ''
    for line in (ROOT/'research/tools/annotations/depth-4.txt').read_text(encoding='utf-8').splitlines():
        if line.startswith('= '):
            here = line[2:].strip()
        elif here == slug and ' :: ' in line and line[0] != '#':
            k, text = line.split(' :: ', 1)
            if k not in out or 'deep' in out[k]:
                raise ValueError(f'{slug}: {k}')
            out[k]['deep'] = text
    return out


def build(slug, e):
    page = ROOT/'read'/(slug+'.html')
    t = page.read_text()
    m = re.search(r'(<script id="paper-data" type="application/json">)(.*?)(</script>)', t, re.S)
    data = json.loads(m[2])
    data.pop('companion', None)
    data['source'] = e.get('html', '')
    for key in ('heading', 'lead', 'outcome'):
        if key in e:
            data[key] = e[key]
    if 'keys' in e:
        data['guide'], data['keys'] = notes(e.get('text', slug)), e['keys']
        data['roadmap'] = [['front', 'Front page', 'Title and abstract']]
    body = '<div id="transcript"></div>'
    if slug == 'other-13':
        # data-r on each passage names its note. "r3-2~2" repeats the note r3-2.
        folder = ROOT/'research/tools/annotations'
        text = (ROOT/'assets/papers/other-13-text.html').read_text()
        for key, note in json.loads((folder/'other-13-regions.json').read_text()).items():
            data['x'][key] = dict(data['x'][note[1]]) if isinstance(note, list) else note
        data['regions'] = True
        body = '<div id="transcript">'+text+'</div>'
    if 'text' in e:
        body = '<div id="transcript">'+(ROOT/'assets/papers'/(e['text']+'-text.html')).read_text()+'</div>'
        t = re.sub(r'(<a target="_blank" rel="noopener" href=")[^"]*(">Research source ↗</a>)', lambda k: k[1]+e['abs']+k[2], t)
        t = re.sub(r'(<a target="_blank" rel="noopener" href=")[^"]*(">Original paper ↗</a></footer>)', lambda k: k[1]+e['abs']+k[2], t)
    copy = (f'<p class="copynote">The full text of the paper by {escape(e["by"])}, reproduced from <a href="{e["abs"]}" target="_blank" rel="noopener">{e["src"]}</a> under '
            f'<a href="{e["url"]}" rel="noopener">{e["lic"]}</a>. {CHANGES} {e.get("status", "")}</p>')
    a, b = t.index('  <p class="copynote">'), t.index(' <aside class="panel" id="panel"')
    t = t[:a]+'  '+copy+'\n  <p id="loading" role="status">Preparing the paper…</p>\n  '+body+'\n </article>\n'+t[b:]
    payload = json.dumps(data, ensure_ascii=False, separators=(',', ':')).replace('<', r'\u003c')
    t = re.sub(r'(<script id="paper-data" type="application/json">).*?(</script>)', lambda k: k[1]+payload+k[2], t, flags=re.S)
    t = t.replace('· Reading guide</span>', '· Research paper, explained</span>').replace('id="start">Explore the guide<', 'id="start">Walk me through it<')
    t = re.sub(r'native\.js\?v=\w+', 'native.js?v=871037a250', t)
    t = re.sub(r'study\.js\?v=\w+', 'study.js?v=29', t)
    t = re.sub(r'native\.css\?v=\w+', 'native.css?v=full4', t)
    page.write_text(t)
    print(slug, len(data['x']), 'notes', len(data.get('guide', {})), 'numbered notes')


if __name__ == '__main__':
    for slug, e in EDITIONS.items():
        build(slug, e)
