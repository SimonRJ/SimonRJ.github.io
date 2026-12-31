# Optimal reflected cycles for integer weights

Simon Watts · Version 1.0.0 · 22 December 2026

This project supports Parts III to VI of the unified paper in ../manuscript/main.pdf.

## Reproduce

On 64-bit Linux with Lean 4.37.1, leanchecker, Bash, GNU coreutils and Python 3.10 or later, run **bash verify.sh** from a clean extraction. No Mathlib installation is required. LocalWitness uses substantial memory. The five directories have separate import paths because some module names coincide.

For the general theorem and the three refinements run **bash anc/optimal/verify.sh**. This builds and replays 51 modules in isolation. The full suite also checks 402 partition modules, 8 codec modules, 10 engine modules and 32 alignment modules. Ten additional Lean files in partition serve as drivers, audit scripts or entry points. Counts include repeated modules across groups.

## Main declarations in OPAC.Variation.Perm

- Theorem 1.1 — universal in Universal.lean and complete in Closure.lean.
- Corollary 1.2 — fixedOptimum and fixedPrice in FixedThreshold.lean.
- Proposition 1.3 — spectrum and ceilingAttained in Ceiling.lean.
- Proposition 1.4 — slackIdentity in Slack.lean and slackEquality, largeWindow and noOuter in EqualityB.lean.
- Proposition 4.2 — restore, inventoryB, labelling, optimalEnumeration and leastEnumeration in the files listed in claims.tsv.

The declaration index claims.tsv links paper labels with the formal statements. The proofs verify the specified models and hypotheses. Historical priority and the prose are outside their scope. The finite enumeration is a separate test. This problem concerns prescribed reflection and integer distances. It does not claim a resolution of OPAC-001.

The author directed the research with extensive AI assistance as described in the paper. The code is MIT licensed. The paper and figures are CC BY 4.0.
