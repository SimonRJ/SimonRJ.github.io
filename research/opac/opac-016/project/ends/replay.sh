#!/bin/bash
set -eu
python3 constants.py >constants.log
python3 angle.py >angle.log
g++ -O3 -std=c++17 edge.cpp -lgmpxx -lgmp -o edge
for r in 17 18; do for j in 0 1; do
  ./edge "$r" "$j" 40000 >A"$r""$j"
done; done 2>edge.log
python3 knots.py >knots.log
g++ -O3 -std=c++17 -fopenmp finite.cpp -lgmpxx -lgmp -o finite
OMP_NUM_THREADS=1 ./finite >finite.log
cat constants.log angle.log edge.log knots.log finite.log
python3 uniform.py >uniform.log
cat uniform.log
