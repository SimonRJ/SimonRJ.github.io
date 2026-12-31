#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
ulimit -s 262144
export LEAN_NUM_THREADS=1
sha256sum -c SHA256SUMS
bash anc/optimal/verify.sh
(cd anc/optimal; export LEAN_PATH=.; python3 build.py InverseRoute WordSize Table IndexRange DirectStep OrderedPath QuotientCost Blocks Worked Necessity Rotations Drops Transport FixedThreshold EqualityB)
(cd anc/partition; bash verifyUniversal.sh; bash replay.sh; bash verifyExtras.sh)
bash anc/codecs/verify.sh
(cd anc/codecs; bash build-local.sh)
bash anc/engine/verify.sh
python3 enumerate_small.py > small-output.txt
diff -u small-results.txt small-output.txt
mkdir -p audit
(cd audit; python3 ../compare_declarations.py ..)
