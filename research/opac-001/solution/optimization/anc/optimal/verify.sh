#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cp ./*.lean build.py "$tmp/"
cd "$tmp"
export LEAN_PATH="$PWD" LEAN_NUM_THREADS=1
ulimit -s 262144
lean --version | grep -F 'version 4.37.1,'
if grep -nwE 'sorry|admit|axiom|native_decide|unsafe|sorryAx' *.lean; then exit 1; fi
python3 build.py InverseRoute WordSize Table IndexRange DirectStep OrderedPath QuotientCost Blocks Worked Necessity Rotations Drops Transport FixedThreshold EqualityB | tee build.log
if grep -E 'sorryAx|declaration uses .sorry' build.log; then exit 1; fi
for name in complete universal quotient parity ceilingAttained slackIdentity slackEquality leastEnumeration; do
 grep -F "'OPAC.Variation.Perm.$name' depends on axioms: [propext, choice, Quot.sound]" build.log
done
for name in predecessor optimalStep queries massBound polynomial; do
 grep -F "'OPAC.Route.$name' depends on axioms: [propext, Classical.choice, Quot.sound]" build.log
done
grep -F "'OPAC.Words.triples' depends on axioms: [propext, Classical.choice, Quot.sound]" build.log
for name in binaryWords costFormula;do grep -E "OPAC.Words.$name.*depends on axioms: \[propext, (Classical\.)?choice, Quot.sound\]" build.log;done
for name in Variation.Perm.fromCounts Words.parityCount Words.rotationJump Words.twoOnes Variation.Perm.fallsQuotient Variation.Perm.seedTest;do grep -E "OPAC.$name.*depends on axioms: \[propext, (Classical\.)?choice, Quot.sound\]" build.log;done
for m in *.lean; do
 test -f "${m%.lean}.olean"
 leanchecker -v "${m%.lean}"
done
echo 'Verified all local modules.'
