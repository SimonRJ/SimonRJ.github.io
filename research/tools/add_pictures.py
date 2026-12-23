"""Connect every reader to the shared activities. Safe to run again."""
import re
from pathlib import Path
ROOT = Path(__file__).resolve().parents[2]
V = '5'
TAGS = (f'<link rel="stylesheet" href="../assets/papers/labs.css?v={V}">\n'
        f'<script src="../assets/papers/labs.js?v={V}" defer></script>\n'
        f'<script src="../assets/papers/labs-plan.js?v={V}" defer></script>\n'
        f'<script src="../assets/papers/inline.js?v={V}" defer></script>\n')
for page in sorted((ROOT/'read').glob('*.html')):
    t = page.read_text()
    t = re.sub(r'<(?:link|script)[^>]*assets/papers/(?:labs|labs-plan|inline)\.(?:css|js)[^>]*>(?:</script>)?\n', '', t)
    assert t.count('</head>') == 1, page
    # Before the first deferred script, so the reader finds everything ready.
    t, n = re.subn(r'(?=<script src="\.\./assets/formula\.js)', TAGS, t, count=1)
    assert n == 1, page
    page.write_text(re.sub(r'reader\.js\?v=\w+', 'reader.js?v=pics1', t))
native = ROOT/'assets/papers/native.js'
native.write_text(re.sub(r'reader\.js\?v=\w+', 'reader.js?v=pics1', native.read_text()))
