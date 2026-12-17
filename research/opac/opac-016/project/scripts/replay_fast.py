#!/usr/bin/env python3
"""Rerun the fast numerical certificate scripts and compare with the shipped logs.

Run from the project folder:  python3 scripts/replay_fast.py
Needs Python 3.11+ with SymPy. Takes about five minutes (joint/check.py is the slow one).
The slow C++ midpoint computation in mid/ (about 11 CPU-hours) is not included;
run `cd mid && bash replay.sh` separately for that.
"""
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
RUNS = [
    (".", "crosscheck.py", "crosscheck.log"),
    (".", "finish.py", "finish.log"),
    ("tail", "verify.py", "verify.log"),
    ("joint", "check.py", "check.log"),
    ("joint", "large.py", "large.log"),
    ("joint", "far.py", "far.log"),
    ("dense", "dense.py", "dense.log"),
    ("sparse", "verify.py", "verify.log"),
    ("mult", "check.py", "check.log"),
]

failed = False
for folder, script, log in RUNS:
    where = ROOT / folder
    run = subprocess.run([sys.executable, script], cwd=where, capture_output=True, text=True)
    reference = (where / log).read_text()
    if run.returncode != 0:
        print(f"FAIL  {folder}/{script} exited with {run.returncode}")
        print(run.stderr[-2000:])
        failed = True
    elif run.stdout != reference:
        print(f"DIFF  {folder}/{script} output differs from {folder}/{log}")
        failed = True
    else:
        print(f"OK    {folder}/{script} matches {folder}/{log}")

sys.exit(1 if failed else 0)
