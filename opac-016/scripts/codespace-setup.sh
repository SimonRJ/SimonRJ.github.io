#!/bin/bash
# Runs once when the OPAC-016 Codespace is created (see .devcontainer/opac-016/).
set -eu
cd "$(dirname "$0")/.."
# Lean toolchain manager. The exact Lean version comes from lean-toolchain.
curl -sSfL https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh \
  | sh -s -- -y --default-toolchain none
export PATH="$HOME/.elan/bin:$PATH"
# Tools for the numerical certificates (Python, SymPy, NumPy, GMP for mid.cpp).
sudo apt-get update -qq
sudo apt-get install -y -qq python3-pip libgmp-dev g++ >/dev/null
pip3 install --quiet --break-system-packages sympy numpy scipy
# Download prebuilt mathlib instead of compiling it.
lake exe cache get
echo "Setup finished. Run: python3 scripts/check_axioms.py"
