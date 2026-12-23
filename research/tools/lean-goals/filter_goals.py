"""Turn the raw output of Goals.lean into one entry per tactic step.

Goals.lean prints every tactic node Lean elaborated, including wrapper
nodes (tactic sequences, `by`, macro expansions). This keeps only the
outermost real tactic at each place in the source, so a reader sees one
step per tactic they can see in the file, with Lean's own goals before
and after it.

Usage: python3 filter_goals.py raw.jsonl > steps.json
"""
import json, sys

SKIP = {
    'Lean.Parser.Term.byTactic', 'by', 'Lean.Parser.Tactic.tacticSeq',
    'Lean.Parser.Tactic.tacticSeq1Indented', 'Lean.Parser.Tactic.tacticSeqBracketed',
    'null', '«;»', 'focus', '«]»', 'Lean.Parser.Tactic.paren',
    'Lean.Parser.Tactic.withAnnotateState', 'Lean.Parser.Tactic.rotateRight',
    'Lean.Parser.Tactic.tacticTry_', 'Lean.Parser.Tactic.first',
    'Lean.Parser.Tactic.focus', 'Lean.Parser.Tactic.tacticRefine_lift_',
    'Lean.cdot', 'cdot',
}

def key(e):
    return (e['l0'], e['c0'], -e['l1'], -e['c1'])

def inside(a, b):
    """True when a lies inside b (b not equal to a)."""
    return (b['l0'], b['c0']) <= (a['l0'], a['c0']) and (a['l1'], a['c1']) <= (b['l1'], b['c1']) and a is not b

def main(path):
    raw = [json.loads(l) for l in open(path, encoding='utf-8')]
    real = [e for e in raw if e['kind'] not in SKIP]
    real.sort(key=key)
    kept = []
    for e in real:
        if any(inside(e, k) for k in kept):
            continue
        if kept and (kept[-1]['l0'], kept[-1]['c0'], kept[-1]['l1'], kept[-1]['c1']) == (e['l0'], e['c0'], e['l1'], e['c1']):
            continue
        kept.append(e)
    out = [{'line': e['l0'], 'col': e['c0'], 'endLine': e['l1'], 'endCol': e['c1'],
            'tactic': e['kind'].split('.')[-1], 'before': e['before'], 'after': e['after']} for e in kept]
    json.dump(out, sys.stdout, ensure_ascii=False, indent=0)

if __name__ == '__main__':
    main(sys.argv[1])
