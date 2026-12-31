# Verification of the executable action

The clean build in clean-build.log was run with Lean 4.37.1 from a fresh copy of the source directory using bash check-total.sh in anc. This replays 47 modules including HybridTotal. The separate full-project logs one level up are historical. They include unrelated proofs and the prior version of the index. The imported modules in this targeted build are sufficient to check the new results without using recorded wires.

The final six axiom reports in the clean log apply to forwardTotal, backwardTotal, evaluateForward, evaluateBackward, executableLaws and inverseLaws. All use only propext, Classical.choice and Quot.sound. The proofs allow classical reasoning. The executable code itself uses explicit signed transfers.

The native Lean driver TotalCheck.lean checked all inputs at sizes 4 and 5. See native-test.log. The separate Python harness calls the Lean executable, records both maps and checks their laws independently on those sizes and 9. See examples.log, nine.log and roundtrip.log. This harness does not call strips.py. It makes no claim of proving that Python program equivalent to Lean.

The link check is for internal PDF destinations. The label check compares the index to TeX numbers, pages and source paths. Neither checks the mathematical content of prose or the availability of third-party websites.
