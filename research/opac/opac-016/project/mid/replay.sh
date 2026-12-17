#!/bin/bash
set -euo pipefail
g++ -O3 -std=c++17 -fopenmp -D_GLIBCXX_ASSERTIONS mid.cpp -lgmpxx -lgmp -o mid
./mid >mid.log
python3 verify.py >check.log
cat check.log
