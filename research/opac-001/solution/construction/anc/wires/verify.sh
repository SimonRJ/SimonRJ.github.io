#!/usr/bin/env bash
# Kernel certificates for the stored wires. Run after signed/verify.sh and check.sh.
# usage: bash wires/verify.sh [workers]     Allow about 2 GB for each worker. Files are independent until the last step.
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_PATH=.:..:../signed LEAN_NUM_THREADS=1
ulimit -s 262144
one(){ lean -s262144 -o "$1.olean" "$1.lean" && leanchecker -v "$1" && echo "PASS $1"; }
export -f one
ls Wire[0-9]*_*.lean | sed 's/\.lean$//' | xargs -P "${1:-1}" -I{} bash -c 'set -e; one {}'
for f in Wires*.lean; do one "${f%.lean}"; done
