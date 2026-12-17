#!/bin/bash
set -eu
for name in Overview Core Central dense/Dense sparse/Sparse joint/Far joint/Moments mid/Midpoint mid/Quantile mult/Several Formal insert/Insertion ends/Ends ends/UniformBoundary
do
 test -f "$name.tex"
 d=$(dirname "$name")
 stem=$(basename "$name")
 (
  for k in 1 2; do 
   pdflatex -interaction=nonstopmode -halt-on-error -output-directory="$d" "$name.tex" >currentlog || { tail -15 currentlog; exit 1; }
  done
  printf '%s  ' "$name"
  pdfinfo "$name.pdf" |grep 'Pages:'
  grep -E 'Overfull|Underfull' "$name.log" |head -5
 )
done
