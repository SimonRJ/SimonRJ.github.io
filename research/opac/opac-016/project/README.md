# OPAC-016 · Part XVI

Private working notes for Simon Watts, 17 December 2026. AI-assisted research. This is a proposed affirmative argument for every nonempty partition. It is still undergoing review and Lean formalisation. No publication is implied.

## Read the argument

Open OPAC016-Candidate-v16.pdf. The cover links to each note. Physical pages 2–4 state the question, explain the proof and locate the earlier inputs. Pages 5–15 contain the induction and central estimates. Pages 16–61 supply the auxiliary arguments. Pages 62–66 explain the formal target and the remaining assumptions.

The earlier working notes are collected in prior/Earlier-Notes.pdf, with bookmarks by part number. Original code, sources and logs through Part XV are stored in the unmodified prior/OPAC016-Lean-Checkpoint-v15.zip. The previous ZIPs are nested in order. Earlier statements of what remained open describe their respective checkpoints. The full set of historical calculations has not been rerun for this edition.

The files insert/Insertion.pdf, ends/Ends.pdf and ends/UniformBoundary.pdf explore separate endpoint estimates. They are supplementary and are not used for the new all-types conclusion.

## Verify the archive

Use a fresh extraction. The replay commands overwrite the corresponding local logs.

    sha256sum -c SHA256SUMS

## Check Lean

Use Lean 4.19.0 and mathlib v4.19.0. From the directory with lakefile.toml, in an environment with the standard Lean tools and access to mathlib, run

    lake update
    lake exe cache get
    lake env bash check.sh

A second option with Python 3.11 or newer is

    lake env python3 clean_build.py

This option creates a temporary build directory containing only the local Lean sources, uses four workers, and writes lean.log. It rejects unexpected diagnostic output and checks that the printed dependencies are confined to the standard axioms. The directory path is printed so the generated build files can be inspected or removed. No external numerical script is invoked from the formal proofs.

The delivered 135 Lean modules have 575 printed dependency checks, including two theorems using no axioms. The number of checks is not a measure of how much mathematics remains. The log reports only dependencies of the statements as written. It cannot establish the premises of a conditional theorem.

### Formal target and proof obligations

OPAC016.lean defines Valley.Problem on actual permutations. The formalisation uses the equivalent descent-set problem. The representation-theoretic equivalence is cited in the notes. The final implication is CoreStep.allTypesBlocks in BlockMoments.lean. It refines CoreStep.allTypes16 in AllTypes.lean. Neither theorem asserts Valley.Problem without hypotheses.

The parameters include a linearly ordered field and integer rounding. The four inputs still needed are

1. BlockConditions. This includes the two orientations of the central slope and height comparisons, central concavity, additive means and variances, single-block moment bounds and the mixed midpoint inequality. The moment bounds for the actual mixed coefficients follow in Lean from the single-block inputs.
2. Singles16. This gives the sign change of first differences on a single eligible length, from the rectangle argument of Part XIV.
3. The no-core case. This is the earlier reduction for partitions in which each length is outside the range r ≥ 17, s ≥ 41, rs > 6144. Those partitions can have unbounded weight.
4. Factors. This classifies the ordinary raw rows, the possible translated five-cycle kernel and the product of the remaining repeated odd lengths. A substantial amount of supporting algebra has been formalised. The full application to the label counts still needs to be supplied.

Given these inputs the proof constructs the bands and product decomposition. It uses the tail comparison to establish the slope signs in the exterior, proves the induction, and assembles the rows on the original support. The theorem does not require an external oracle for the polynomial table or a global counterexample search.

See MomentScope.md and PackedChecks.md for details on the moment modules and the 66 kernel-verified rectangles. The earlier scripts and the supplementary Lean modules do not add axioms to the final implication.

## Replay the new calculations

Use Python 3.11 with SymPy, a C++17 compiler with OpenMP and the GMP and GMP C++ development libraries. Keep Python assertions enabled. Run

    bash replay.sh

The root script runs the central error calculation and the exact comparison between the Python and Lean polynomial tables. It then runs the tail, moment, frequency, midpoint, odd-product and supplementary checks. The C++ programs produce fresh timing data. Compare the mathematical outputs, since runtime varies. For the principal proof only, the insert and ends subdirectories can be skipped. Standalone rational checks for the 56 tail records are available with

    (cd tail && python3 verify.py)

The verifier uses Bernstein coefficients. It requires neither an optimiser nor floating-point decisions. The certificate search in tail/build.py and tail/generate.py uses NumPy and SciPy. Running the search overwrites the local table and can choose different coefficients. It is included only for provenance. Lean checks the included table independently through its proved sign algorithm. The other analytic and computational arguments are external to the Lean proof unless expressly identified.

## Rebuild the notes

Use a normal TeX Live installation with Latin Modern, pdfinfo, Python with PyMuPDF and DejaVu fonts. If required, set OPAC_FONTS to the folder of DejaVu TrueType fonts.

    bash pdf.sh
    python3 combine.py

The individual notes have their own page numbers. The cover uses physical page numbers in the combined document. The zip includes the compiled PDFs.
