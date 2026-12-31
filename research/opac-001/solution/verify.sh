#!/usr/bin/env bash
# Run once from a fresh extraction. Allow about 15 hours on two cores and 7 GB of free memory.
set -euo pipefail
cd "$(dirname "$0")"
ulimit -s 262144
export LEAN_NUM_THREADS=1 PYTHONOPTIMIZE=0
unset LEAN_PATH
lean --version | grep -F 'version 4.37.1,'
sha256sum --quiet -c SHA256SUMS
mkdir -p log
run() {
 local name="$1"
 shift
 if "$@" >"log/$name.log" 2>&1; then echo "PASS $name"; else echo "FAIL $name";tail -16 "log/$name.log";exit 1;fi
}
run compression python3 audit/strip_inverse.py
diff -u audit/strips.txt log/compression.log
run enumeration python3 audit/enumerate_actions.py
diff -u audit/actions.txt log/enumeration.log
run signed bash construction/anc/signed/verify.sh
run strips bash construction/anc/check.sh
run evaluator bash construction/anc/check-total.sh
run ferrers bash construction/anc/grid/verify.sh
run earlier850 bash construction/anc/wires/verify.sh 1
run optimization bash optimization/verify.sh
run readback python3 audit/readback.py
for pair in 'general:universal' 'threshold:fixedOptimum' 'enumeration:leastEnumeration' 'rank:rankSharp' 'crank:crankSharp';do
 label=${pair%:*}; name=${pair#*:}
 if grep -hF "SOURCE " log/*-types.txt |grep -F ".$name TYPE " >"log/$label-dependencies.txt";then echo "PASS $label ($name)";else echo "FAIL $label";exit 1;fi
done
run extract python3 -m zipfile -e stored-wires/OPAC-001-Kernel-10423.zip log/wire-build
K=log/wire-build/OPAC-001-Kernel-10423
(cd "$K";sha256sum --quiet -c SHA256SUMS)
run stored-wires python3 "$K/build_all.py" 2
run readback-stored python3 audit/readback.py stored
python3 audit/ledger.py "$K/OPAC-001-Wires-10423.tsv"
