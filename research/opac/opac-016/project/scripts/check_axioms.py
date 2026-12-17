#!/usr/bin/env python3
"""Build the Lean project and check what every theorem depends on.

Usage (from the project folder):
    python3 scripts/check_axioms.py            # runs `lake build` and checks its output
    python3 scripts/check_axioms.py --clean    # deletes the project's own build first
    python3 scripts/check_axioms.py --log F    # checks a saved build log instead

It fails if the build fails, if any theorem uses `sorry`, or if any theorem
depends on an axiom other than Lean's three standard ones. It also lists
every difference from the reference report in lean.log, so new or changed
theorems are easy to spot.
"""
import re
import shutil
import subprocess
import sys
from pathlib import Path

STANDARD = {"propext", "Classical.choice", "Quot.sound"}
PATTERN = re.compile(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)")
ROOT = Path(__file__).resolve().parent.parent


def reports(text):
    found = {}
    for name, axioms in PATTERN.findall(text):
        found[name] = frozenset(a.strip() for a in axioms.split(",") if a.strip())
    return found


def main():
    args = sys.argv[1:]
    if "--log" in args:
        text = Path(args[args.index("--log") + 1]).read_text()
        code = 0 if "error:" not in text else 1
    else:
        if "--clean" in args:
            shutil.rmtree(ROOT / ".lake" / "build", ignore_errors=True)
        run = subprocess.run(["lake", "build"], cwd=ROOT, capture_output=True, text=True)
        text = run.stdout + run.stderr
        (ROOT / "build-output.log").write_text(text)
        code = run.returncode

    problems = []
    if code != 0:
        problems.append("lake build failed; see build-output.log")
    if "declaration uses 'sorry'" in text:
        problems.append("a declaration uses sorry")
    for line in text.splitlines():
        if re.search(r"\berror:", line):
            problems.append(line.strip())

    new = reports(text)
    reference = reports((ROOT / "lean.log").read_text())
    for name, axioms in sorted(new.items()):
        extra = axioms - STANDARD
        if extra:
            problems.append(f"{name} depends on non-standard axioms: {sorted(extra)}")

    changed = sorted(n for n in new if n in reference and new[n] != reference[n])
    added = sorted(n for n in new if n not in reference)
    missing = sorted(n for n in reference if n not in new)

    print(f"Axiom reports in this build: {len(new)} (reference lean.log: {len(reference)})")
    if added:
        print(f"New theorems not in lean.log ({len(added)}):")
        for n in added:
            print("   ", n, sorted(new[n]))
    if changed:
        print(f"Theorems whose axioms changed ({len(changed)}):")
        for n in changed:
            print("   ", n, sorted(reference[n]), "->", sorted(new[n]))
    if missing and len(new) > 0:
        print(f"{len(missing)} reference theorems were not rebuilt this time "
              "(normal if their modules were already compiled; use --clean for a full check)")
    final = "CoreStep.allTypesBlocks"
    if final in new:
        print(f"{final} depends on {sorted(new[final])}")

    if problems:
        print("\nFAILED")
        for p in problems:
            print("  -", p)
        sys.exit(1)
    print("\nOK: build succeeded, no sorry, only standard axioms.")
    print("Reminder: CoreStep.allTypesBlocks is an implication. Its four hypotheses are still unproved.")


if __name__ == "__main__":
    main()
