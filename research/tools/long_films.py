"""The long films in assets/long, as the problem pages need them."""
from hashlib import sha256
from pathlib import Path
ROOT = Path(__file__).resolve().parents[2]


def stamped(name):
    return '/assets/' + name + '?v=' + sha256((ROOT / 'assets' / name).read_bytes()).hexdigest()[:12]


def entry(name):
    """The record of the film assets/long/<name>.js, or None when it has not been made yet."""
    if not (ROOT / 'assets/long' / (name + '.js')).is_file():
        return None
    return {"id": name, "src": stamped('long/' + name + '.js'),
            "kit": [stamped(n) for n in ('long/kit.css', 'films/kit.js', 'long/kit.js')]}
