"""Build the full-text readers added after the December 2026 licence review.

Notes live in research/tools/annotations/<slug>.txt, one per line:
label | kind | heading | explanation | why it is here | picture
Labels are the paper's own numbers. "pf Lemma 2.1" is a proof, "§3.1" a section.
OPAC-005, OPAC-008, Other-15 and Other-16 load their pinned arXiv HTML. Other-13
is stored here because its source is a GitHub repository under Apache 2.0.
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
    return out


def build(slug, e):
    page = ROOT/'read'/(slug+'.html')
    t = page.read_text()
    m = re.search(r'(<script id="paper-data" type="application/json">)(.*?)(</script>)', t, re.S)
    data = json.loads(m[2])
    data.pop('companion', None)
    data['source'] = e['html']
    if 'keys' in e:
        data['guide'], data['keys'] = notes(slug), e['keys']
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
    copy = (f'<p class="copynote">The full text of the paper by {escape(e["by"])}, reproduced from <a href="{e["abs"]}" target="_blank" rel="noopener">{e["src"]}</a> under '
            f'<a href="{e["url"]}" rel="noopener">{e["lic"]}</a>. {CHANGES} {e["status"]}</p>')
    a, b = t.index('  <p class="copynote">'), t.index(' <aside class="panel" id="panel"')
    t = t[:a]+'  '+copy+'\n  <p id="loading" role="status">Preparing the paper…</p>\n  '+body+'\n </article>\n'+t[b:]
    payload = json.dumps(data, ensure_ascii=False, separators=(',', ':')).replace('<', r'\u003c')
    t = re.sub(r'(<script id="paper-data" type="application/json">).*?(</script>)', lambda k: k[1]+payload+k[2], t, flags=re.S)
    t = t.replace('· Reading guide</span>', '· Research paper, explained</span>').replace('id="start">Explore the guide<', 'id="start">Walk me through it<')
    t = re.sub(r'native\.js\?v=\w+', 'native.js?v=full2', t)
    t = re.sub(r'study\.js\?v=\w+', 'study.js?v=22', t)
    page.write_text(t)
    print(slug, len(data['x']), 'notes', len(data.get('guide', {})), 'numbered notes')


if __name__ == '__main__':
    for slug, e in EDITIONS.items():
        build(slug, e)
