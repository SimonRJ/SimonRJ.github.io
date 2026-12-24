"""Build assets/papers/notes/<slug>.js from research/tools/notes/<slug>.txt and link it in the reader page.

Every sentence and displayed formula of a paper has a note of its own. OPAC-038 is the standard to meet.
In the text file:

@s TeX | meaning                      what a symbol means in this paper
@l TeX | meaning                      a plain letter, explained only in the formula walkthrough
= key | first words of the sentence   which sentence the next line explains (the key comes from assets/papers/sentences.js)
head | say | why | viz [| kind]       its note. viz is a key of the reader's own pictures, or -
                                      viz@state opens a picture at a frame or in a given state
+ text                                a further paragraph of the explanation
> step | reason                       one line of a small calculation that the reader plays step by step
? question | right | wrong ... | why  a question to try
~ viz@state                           another picture for this part

python3 research/tools/sentence_notes.py [slug ...]
"""
from hashlib import sha256
from pathlib import Path
import json, re, sys
ROOT = Path(__file__).resolve().parents[2]
SRC = ROOT/'research/tools/notes'
OUT = ROOT/'assets/papers/notes'
MATH = re.compile(r'(\$\$[\s\S]+?\$\$|\$(?:[^$\\]|\\.)+\$)')


def cells(line):
    hold = []
    def keep(m): hold.append(m[0]); return '\x01%d\x01' % (len(hold)-1)
    return [re.sub('\x01(\\d+)\x01', lambda m: hold[int(m[1])], p).strip() for p in re.split(r'\s\|\s', MATH.sub(keep, line)+' ')]


def safe(s):
    """A < or > inside maths would be read as the start of a tag."""
    if s.count('$') % 2: raise SystemExit('unbalanced $ in: '+s[:120])
    return MATH.sub(lambda m: m[0].replace('<', r'\lt ').replace('>', r'\gt '), s)


def read(slug):
    symbols, letters, notes, key, row, done = [], [], {}, None, None, True
    for l in (SRC/f'{slug}.txt').read_text(encoding='utf-8').splitlines():
        l = l.rstrip()
        if not l or l.startswith('%'): continue
        if l == '@partial': done = False
        elif l.startswith('@s '): a, b = l[3:].split(' | ', 1); symbols.append([a.strip(), safe(b.strip())])
        elif l.startswith('@l '): a, b = l[3:].split(' | ', 1); letters.append([a.strip(), safe(b.strip())])
        elif l.startswith('= '): key, row = l[2:].split(' | ')[0].strip(), None
        elif l[:2] in ('+ ', '> ', '? ', '~ ') and row:
            c = [safe(x) for x in cells(l[2:])]
            if l[0] == '~': row[3] = c[0]; continue
            while len(row) < 5: row.append('')
            if len(row) < 6: row.append({})
            if l[0] == '+': row[5].setdefault('p', []).append(' | '.join(c))
            elif l[0] == '>': row[5].setdefault('w', []).append([c[0], ' '.join(c[1:])])
            else:
                if len(c) < 4: raise SystemExit(f'{slug}: a question needs two answers and a reason: {l[:80]}')
                row[5]['q'] = [c[0], c[1:-1], c[-1]]
        else:
            row = [safe(c) for c in cells(l)]
            if key is None or key in notes or len(row) < 3: raise SystemExit(f'{slug}: bad line {l[:100]}')
            notes[key] = row
    return dict(s=symbols, l=letters, n=notes, done=done)


def build(slug):
    d = read(slug)
    OUT.mkdir(exist_ok=True)
    out = OUT/f'{slug}.js'
    out.write_text('window.SENTENCE_NOTES='+json.dumps(d, ensure_ascii=False, separators=(',', ':')).replace('</', '<\\/')+';\n', encoding='utf-8')
    page = ROOT/f'read/{slug}.html'
    t = page.read_text(encoding='utf-8')
    v = lambda p: sha256(p.read_bytes()).hexdigest()[:10]
    t = re.sub(r'(assets/formula\.js)\?v=\w+', lambda m: m[1]+'?v='+v(ROOT/'assets/formula.js'), t)
    t = re.sub(r'<script src="\.\./assets/papers/(?:sentences|notes/[\w-]+)\.js[^>]*></script>\n?', '', t)
    tags = f'<script src="../assets/papers/notes/{slug}.js?v={v(out)}" defer></script>\n<script src="../assets/papers/sentences.js?v={v(ROOT/"assets/papers/sentences.js")}" defer></script>\n'
    t, n = re.subn(r'(<script src="\.\./assets/papers/native\.js)', lambda m: tags+m[1], t, count=1)
    if not n: raise SystemExit(slug+': no native.js in the page')
    page.write_text(t, encoding='utf-8')
    print(slug, len(d['n']), 'notes,', len(d['s']), 'symbols')


if __name__ == '__main__':
    for s in sys.argv[1:] or [f.stem for f in sorted(SRC.glob('*.txt'))]: build(s)
