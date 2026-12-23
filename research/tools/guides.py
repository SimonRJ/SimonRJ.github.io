"""Put the numbered notes of research/tools/annotations/<slug>.txt into readers that had only general notes.

Same format as full_editions.py: label | kind | heading | explanation | why it is here | picture
Run after editing the notes. It changes only the page data, never the paper."""
import json, re, sys
from full_editions import ROOT

SOURCE = {'opac-022': 'opac-021'}
SLUGS = 'opac-002 opac-012 opac-017 opac-020 opac-021 opac-022 opac-030 stanley-01b stanley-04 stanley-17'.split()
V = '29'


def notes(slug):
    out = {}
    for line in (ROOT/f'research/tools/annotations/{slug}.txt').read_text(encoding='utf-8').splitlines():
        if not line.strip() or line[0] == '#':
            continue
        # Bars inside formulas have no space on both sides.
        row = [x.strip() for x in re.split(r'(?:^|\s)\|(?=\s|$)', line)]+['']*6
        label, kind, head, say, why, viz = row[:6]
        if not (label and kind and head and say) or label in out or any(row[6:]):
            raise SystemExit(slug+': '+line[:90])
        out[label] = {k: v for k, v in dict(kind=kind, head=head, say=say, why=why, viz=viz).items() if v}
    return out


def main():
    for page in sorted((ROOT/'read').glob('*.html')):
        t = page.read_text()
        slug, src = page.stem, SOURCE.get(page.stem, page.stem)
        if slug in SLUGS and (ROOT/f'research/tools/annotations/{src}.txt').exists():
            m = re.search(r'(<script id="paper-data" type="application/json">)(.*?)(</script>)', t, re.S)
            data = json.loads(m[2])
            data['guide'] = notes(src)
            used = {g.get('viz') for g in data['guide'].values()}-{None}
            if not used <= set(data['keys']) or set(data['keys'])-used:
                raise SystemExit(f'{slug}: pictures {data["keys"]}, notes use {used}')
            t = t[:m.start(2)]+json.dumps(data, ensure_ascii=False, separators=(',', ':')).replace('<', r'\u003c')+t[m.end(2):]
            print(slug, len(data['guide']), 'numbered notes')
        page.write_text(re.sub(r'study\.js\?v=\w+', 'study.js?v='+V, t))


if __name__ == '__main__':
    main()
