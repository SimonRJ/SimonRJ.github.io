#!/usr/bin/env bash
# Checks and publishes the long films of one or more problems, also while someone else is pushing.
#   bash research/tools/publish_long.sh opac-002 [opac-003 ...]
set -eo pipefail
cd "$(dirname "$0")/../.."
[ $# -gt 0 ] || { echo "Name the problems, such as opac-002"; exit 1; }
[ "$(git branch --show-current)" = main ] || { echo "Work on main"; exit 1; }
# A single film works too: opac-002-problem
FILMS=""; IDS=""; for a in "$@"; do id=${a%-problem}; id=${id%-partial}; id=${id%-solution}; IDS="$IDS $id"; if [ "$id" != "$a" ]; then [ -f assets/long/$a.js ] && FILMS="$FILMS $a"; else for k in problem partial solution; do [ -f assets/long/$id-$k.js ] && FILMS="$FILMS $id-$k"; done; fi; done
[ -n "$FILMS" ] || { echo "No long films for $*"; exit 1; }
clean() { git checkout -q -- assets/share 2>/dev/null || true; git ls-files -z '*__pycache__*' | xargs -0 -r git checkout -q -- 2>/dev/null || true; }
node research/tools/check_long_maths.js $IDS
python3 research/tools/check_long.py $FILMS
python3 research/tools/review_long.py $FILMS || { echo 'Not published: this film looks like slides. See the standard in research/LONG_FILMS.md'; exit 1; }
clean
for f in $FILMS; do git add assets/long/$f.js; done
for id in $IDS; do git add research/tools/long_checks/$id.js; done
git commit -qm "Long films: $(echo "$*" | tr a-z A-Z)" || echo "Nothing new to commit"
for try in 1 2 3 4 5; do
  git fetch -q origin main
  # Only these films and their checks are ours. Everything generated is built again on top of the newest version.
  git -c rebase.autoStash=true rebase -q origin/main || { git rebase --abort; echo "REAL CLASH with the other session: look at it by hand"; exit 1; }
  python3 research/tools/build_site.py; python3 research/tools/stamp_films.py; clean
  python3 research/tools/check_library.py --math | tail -1
  git add assets/problems.js assets/films/list.js index.html lean/index.html read problems sitemap.xml
  git diff --cached --quiet || git commit -qm "Long films: pages for $(echo "$*" | tr a-z A-Z)"
  git push -q origin main && { echo "Published:$FILMS"; git log --oneline -1; exit 0; }
  # Someone else pushed first. Drop the generated commit and go again.
  git log -1 --format=%s | grep -q '^Long films: pages for' && { git reset -q --soft HEAD~1; git restore -q --staged .; git checkout -q -- assets/problems.js assets/films/list.js index.html lean/index.html read problems sitemap.xml; }
  sleep $((try * 5))
done
echo "Could not push after five tries"; exit 1
