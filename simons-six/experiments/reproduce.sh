#!/bin/sh
set -eu
cd "$(dirname "$0")"
mkdir -p run
for name in poset graph_verify queen_walk queen_exact latin part_sign_test algtree; do
  g++ -std=c++17 -O3 -march=native "$name.cpp" -o "run/$name"
  case "$name" in
    algtree) "run/$name" 22 ;;
    *) "run/$name" ;;
  esac > "run/$name.txt"
done
python3 contrast.py >run/contrast.txt
