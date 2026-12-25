#!/bin/bash
# publish.sh "message" : build, check, commit and push the explained papers. Commit nothing by hand; never force-push.
cd "$(dirname "$0")/../../.." || exit 1
python3 research/tools/sentence_notes.py && python3 research/tools/stamp.py || { echo BUILD FAILED; exit 1; }
python3 research/tools/check_library.py | tail -3 | tee /tmp/ep-check.txt; grep -q passed /tmp/ep-check.txt || { echo CHECK FAILED; exit 1; }
git checkout -q research/tools/__pycache__ 2>/dev/null
git add research/EXPLAINED_PAPERS.md assets read research/tools/*.py research/tools/notes research/tools/sentence_kit research/tools/originals && git commit -qm "$1"
git pull -q --rebase || { echo "PULL PROBLEM: solve it by hand, never force"; git status --short | head; exit 1; }
git push -q && git log --oneline -1
