#!/bin/bash
set -eu
python3 crosscheck.py >crosscheck.log
python3 finish.py >finish.log
(cd tail && python3 verify.py >verify.log)
(cd joint && python3 check.py >check.log && python3 large.py >large.log && python3 far.py >far.log)
(cd dense && python3 dense.py >dense.log)
(cd sparse && python3 verify.py >verify.log)
(cd mult && python3 check.py >check.log)
(cd insert && python3 insertion.py >insertion.log && python3 quarter.py >quarter.log)
(cd mid && bash replay.sh)
(cd ends && bash replay.sh)
