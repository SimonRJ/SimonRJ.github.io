#!/usr/bin/env bash
# Reassemble the unmodified handover and restore the optional Lean 4.37.1 cache.
set -euo pipefail
cd "$(dirname "$0")"
case "${1:-}" in ""|--source-only) ;; *) echo 'Usage: bash restore.sh [--source-only]' >&2;exit 2;; esac
if [ -e work ]; then echo 'work already exists. Keep it and use the resume instructions in README.md.' >&2;exit 1;fi
tmp=$(mktemp -d .restore.XXXXXXXX)
trap 'rm -rf "$tmp"' EXIT
cat project/part-* >"$tmp/OPAC-001-Claude-Project-8869.zip"
if [[ ${1:-} == --source-only ]];then
  (cd "$tmp";grep 'Claude-Project' ../ARCHIVES.sha256 | sha256sum -c -)
else
  cat cache/part-* >"$tmp/OPAC-001-Resume-8869.zip"
  cat increments/part-* >"$tmp/increments.zip"
  (cd "$tmp";sha256sum -c ../ARCHIVES.sha256)
fi
python3 -m zipfile -e "$tmp/OPAC-001-Claude-Project-8869.zip" "$tmp/work"
(cd "$tmp/work";sha256sum --quiet -c SHA256SUMS)
if [[ ${1:-} != --source-only ]];then
  mv "$tmp/OPAC-001-Resume-8869.zip" "$tmp/work/"
  (cd "$tmp/work";bash prepare-wires.sh)
  python3 -m zipfile -e "$tmp/increments.zip" "$tmp/work/cert"
  (cd "$tmp/work/cert";sha256sum --quiet -c INCREMENTS.SHA256;sha256sum --quiet -c CACHE.SHA256;sha256sum --quiet -c SHA256SUMS
   export LEAN_NUM_THREADS=1 LEAN_PATH=.:signed
   python3 ../queue-status.py)
fi
mv "$tmp/work" work
echo 'Restored work/. See README.md for the next command.'
