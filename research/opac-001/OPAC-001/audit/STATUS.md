# Verification record at 8,869

The signed, strip, total-evaluator and Ferrers verification scripts passed in a clean copy using Lean 4.37.1. The fresh type reports supplied here cover 30 signed declarations and 118 strip declarations. The additional five entries address the compression argument explicitly. The 51-module general optimality verification script passed. The broader partition build is incomplete. A revised proof of outsideSupport in LocalWitness.lean passed a targeted compile and replay with unchanged statement. See LocalWitness.patch for the exact change.

Of 10,423 supplementary wires, 80 at size 19 and 1,474 at size 24 are excluded from this count. The 850 older examples are separate and their fresh replay is incomplete. The 6,881-wire baseline has earlier replay records. Progress8869 was compiled and replayed using a parameter for the baseline. Instantiation with SweepReport.aggregate still requires a clean combined build. Current.lean is supplied for this purpose. The root verification script has not completed end to end.

This is a private draft. The declaration crosswalk includes prior evidence, direct readback and entries for checks yet to run. The names of expected log outputs do not imply that every step has passed. Bibliography order is by first citation.
