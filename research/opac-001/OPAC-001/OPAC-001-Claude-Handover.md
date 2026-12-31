# OPAC-001 · Private handover to Claude
Simon Watts · 23 December 2026 · Frozen checkpoint 8,869

## Instructions to Claude

Continue the single unified paper by Simon Watts. Work privately and return the revised manuscript and evidence to Simon for review. Preserve the existing scope, byline, assistance disclosure, attributions and first-citation bibliography order. Do not introduce new mathematical claims. Your priority is to finish and independently reproduce the current proofs, then update all claims to match the evidence. Treat files in this bundle as the starting point. Do not rely on access to the previous chat, a running process or a temporary file link.

**Start here.** Extract OPAC-001-Claude-Project-8869.zip. Read this document, audit/STATUS.md, audit/REVIEW.md and manuscript/main.tex. On a suitable Linux machine the quickest restart is to place the optional OPAC-001-Resume-8869.zip beside prepare-wires.sh, then run the commands below. The smaller project contains the proof sources without the compiled cache. If you cannot execute Lean, report the limitation and complete the written review. Do not convert a prior log into a fresh verification claim.

## 1. What is frozen

The manuscript is *OPAC-001 and Ramanujan's Partition Congruences: Explicit Bijections, Optimal Rank and Crank Cycles, and Formal Verification*. Use manuscript/main.tex as the sole editable manuscript. The older construction text is preserved as evidence. The unified numbering replaces the earlier Paper A and Paper B numbers. The two main results are Theorem 1.1 and Theorem 10.1. Neither depends on completing the supplementary stored-output table.

| Size | Modulus | Wires | Checked | Pending |
|---:|---:|---:|---:|---:|
| 5 | 7 | 98 | 98 | 0 |
| 19 | 5 | 2,450 | 2,370 | 80 |
| 24 | 5 | 7,875 | 6,401 | 1,474 |
| **Total** | | **10,423** | **8,869** | **1,554** |

Of the 7,283 wires Simon most recently requested, 5,729 have been completed. Each wire is counted once. The proof relates the original signed map to the stored forward and inverse lookups. The ledger OPAC-001-Wires-8869.tsv has 10,283 rows, with 140 previously checked addresses outside it. There are also 850 older examples at sizes 4, 9 and 14 outside the 10,423 entirely. Keep these populations separate. The file pending-8869.tsv contains exactly the 1,554 open rows.

The 6,881 baseline has its own replay records. The current incremental proof checks another 1,988 distinct addresses. In Progress8869.lean, additional proves the new batch and addedDirections proves both directions. extendVerified and countVerified take a UniqueBatch with the exact earlier 6,881-address mask. They combine the masks, prove disjointness and give the new count and the remaining cardinality. The module compiled and passed leanchecker with propext, Classical.choice and Quot.sound. A warning about the exponentiation threshold did not prevent successful replay. **Current.lean has been generated, but its instantiation against the rebuilt baseline has not yet been checked in this run.** Do not claim unconditional full-table agreement on the strength of the ledger. The optional cache may contain extra completed jobs after the freeze. Reconcile them using queue-status.py and a new aggregate before changing the manuscript.

**Tested restart.** A fresh extraction with the optional cache passed both checksum checks and queue-status.py. It recognised 1,990 incremental proofs, giving 8,871 individual checks and 1,552 pending (80 at size 19 and 1,472 at size 24), with 278 shared modules still needed. Addresses 2958 and 5146 finished while the cache was being written and are outside the 8,869 aggregate. This difference is expected. Use the 8,869 figure for citations to the frozen manuscript and regenerate the next aggregate before reporting a higher certified count. A fresh source-only replay of the entire project remains outstanding.

## 2. Restart the wire work

Use Lean and leanchecker 4.37.1, Python 3.10 or later with both python and python3 available, Bash, GNU core utilities, and a Linux x86-64 environment with /proc. The supplied Lean sources use local imports. The toolchain pin and SHA256SUMS are in the root. Allow generous disk space for the clean and working builds. The previous machine had about 9.7 GiB RAM. Prefer more if available. Keep the development builds separate.

From a fresh project extraction, run the following. The optional cache must still be zipped in the root. The script checks the source manifest and cache separately. It will refuse to overwrite an existing cert directory.

```bash
lean --version
command -v leanchecker
bash prepare-wires.sh
bash continue-wires.sh
bash freeze-wires.sh
```

Without the optional cache the preparation script performs an expensive source rebuild first. If it stops at the untested Current module, inspect cold-rebuild.log and repair the integration. Completed earlier modules can be retained. If interrupted with an existing cert directory, inspect the logs before resuming. Avoid running two managers. Run the following from the project root for live counts.

```bash
(cd cert && export LEAN_PATH=.:signed LEAN_NUM_THREADS=1 && python ../queue-status.py)
tail -20 cert/kr/manager
tail -20 cert/kr/recovered
```

The manager consumes the four trace files, which are candidate paths only. It checks reusable Memo modules, then Port modules. A successful proof needs matching source hash, compiled module and successful compiler and independent replay logs. The status script writes kr/pending-addresses and kr/missing-modules. Progress lines in the scheduler omit active jobs. Do not use line counts or a raw DONE message as a proof count.

The continuation script runs manager.py, then recoverfailed.py for failed ports. A failed memo can block many addresses. Inspect the logs, fix the cause and run the manager again until both lists are empty. If the manager aborts unexpectedly, do not run recoverfailed.py against a log without DONE, since it will wait. Rerun the manager once the cause is understood. The separate older resume.sh and multi-process driver commands are historical alternatives. Do not run them alongside this queue.

## 3. Memory and recovery

- Use one Lean thread per job and a 262144 KiB stack. Start with the wire queue alone. The manager has an eight-process ceiling and an estimated 7,600 MiB budget. On smaller hosts reduce both the worker limit and the room calculation in manager.py. On a host with a smaller container limit than /proc/meminfo reports, adjust the budget to the real limit. The kernel aggregate and the large partition modules need extra headroom.
- For a shared transition killed during reduction, compare proofs/Memo*.log and .replay. The existing deep.split strategy separates recursion into small blocks. The default threshold is 675, with a fallback around 485. Reduce it for a stubborn memo and keep new module names distinct. Treat every candidate trace as untrusted until its proof passes.
- Port7902 originally exceeded 4 GiB. The successful proof used LatDirect.lean, LatFast.lean and explicit Route.hop terms generated by fix.py and divide.py. The three intermediate stages and final port each used under 700 MiB. Ports 8360 and 9166 also passed after splitting. Use python divide.py ADDRESS from cert only for an unresolved port with ready prerequisites. Check the actual log if a route is not direct. The specialised lattice shortcut is not guaranteed to fit every path.
- For repeated interruption, stop scheduling cleanly and run the freeze script when sufficient memory is free. Keep OPAC-001-Kernel-6881.zip unchanged in the parent of cert. checkpoint.py uses it to preserve the exact baseline. Preserve snapshot.tsv too. The script writes the new Kernel, Wires and Resume files into the parent directory. Back up an existing checkpoint before regenerating the same count.
- Never use native_decide, sorry, admit, an introduced axiom, a trusted evaluator or a shortened test set to clear a failure. The resume cache is a speed aid. A separate source-only replay is the evidence for the final combined result.

## 4. Close the integration gap

1. After all missing entries pass, freeze again. Require Verified 10423 pending 0. Check that current.tsv has 10,283 unique ledger addresses with no pending rows and that 140 baseline entries are accounted for separately.
2. Extract the newly generated kernel archive into a clean directory without any Resume overlay. Set JOBS=1 on a memory-limited machine. Run bash rebuild.sh and capture stdout, stderr and exit status with pipefail. This is expensive. It must compile SweepReport, the new Progress module, Complete19, Complete24 and Current, and replay them with leanchecker. Do not run it concurrently with the partition build on a small host.
3. Check the exact type of Logged.Strict.current and its axioms. Require zero pending, no duplicate address, all BothWays, and the full mask 2^10423−1. Check Logged.Strict.allSeven, confirmed19 and confirmed24 with their exact table types. The final two names are generated only at full count. Test that the numerically printed mask converts to the expression expected by the table lemmas. If necessary prove the equality as a separate kernel-checked numeral lemma. Do not remove the mask hypothesis without an actual proof.
4. Update the generated README, whose generic intermediate wording can still say remaining tables. Remove superseded status language from the final manuscript and verification notes only after the proof is checked. Archive all final source files, logs, hashes, command lines and the axiom report.

## 5. Finish the manuscript-wide audit

The root verify.sh is a single verification driver for a fresh extraction. Run it in a separate copy. It checks SHA256SUMS, the two independent mathematical tests, signed and strip proofs, total evaluator, Ferrers, the earlier 850 wires, optimisation, partition applications, algorithm projects, type readback and finally the stored wires. It stops at the first failure. Exit 2 at the final ledger step means pending entries, not a completed verification. At this checkpoint, exit 2 is expected if all preceding checks succeed. It has not run to completion as a single command. Use the component scripts for diagnostics and preserve their logs. For a final run, replace the sole archive in stored-wires with the new kernel archive and regenerate the outer manifest in a fresh staging copy.

| Area | Evidence in this handover | Remaining work |
|---|---|---|
| Signed, strips, Ferrers, total evaluator | Clean component scripts passed | Preserve logs and recheck after any changes |
| Earlier 850 examples | Earlier records and partial fresh replay | Finish construction/anc/wires/verify.sh 1 after signed and strip builds |
| General optimality | All 51 local modules passed the standalone verification | Include final declaration and dependency reports |
| Partition, rank, crank, cores | Full rebuild incomplete | Finish partition verifyUniversal.sh, replay.sh and verifyExtras.sh in that order |
| Codecs, engine and alignment | Earlier evidence only for the complete chain | Run optimization/verify.sh, including finite Python checks, comparison and alignment |
| Exact declaration types | 30 signed and 118 strip reports freshly extracted | Run audit/readback.py after all projects build. Resolve every missing type or module and inspect the meaning of the hypotheses |
| Supplement | 8,869 checked including prior record | Complete 1,554, then verify the unconditional combined proof |

The original LocalWitness.lean hit the memory limit during the partition build. The bundled version changes only the proof of outsideSupport. The proof first abstracts the function in the projection and the five-value exclusion argument. This avoids evaluating the costly map during elaboration. The theorem statement and all five missing-image results are unchanged. The modified file passed a targeted build and leanchecker, and the partition build proceeded beyond it. audit/LocalWitness.patch records the exact edit. Use the supplied version and its updated checksums.

The crosswalk manuscript/declarations.tsv has 440 rows, including five extra strip declarations. It maps old project labels to unified numbers and pages. A row can describe a component rather than the full mathematical theorem. The readback files contain the Lean type, reported axioms and direct constants used in the type and body. These are direct dependencies, not the transitive closure. Check each major theorem against its actual hypotheses, including the arithmetic and cost model. In particular inspect OPAC.Port.Direct.OPAC5 and OPAC7, OPAC.Variation.Perm.universal, fixedOptimum, fixedPrice, leastEnumeration, rankSharp, crankSharp, and the prefix-count, codec and alignment declarations. A name match does not establish that the prose says exactly what Lean proves. Do not claim the whole paper is formalised.

## 6. Referee priorities and tests

Read audit/REVIEW.md for the independent derivations. The review of the earlier 8,439 draft raised audit questions, not twelve proved errors. These are the checks already performed and the remaining limits.

- Section 8 now spells out the inverse for padded blanks and zero pairs, the recovered side, quotient indices, area deficit and uniform exponential constant. The first-index argument gives the digit range, nonnegativity, sign recovery, missing positions and the order of limits. Recheck the proof against Strip.unpack, sigLt, fitsBudget, density, exponential, firstRare and the rational-cut formulation. The separate integer tests recovered all inputs in 9,000 compression and 6,804 first-failure cases.
- Corollary 10.2 has a parity and central-defect argument. Check the cases b1=0 and b1>0 independently. The new example has p=5, B=z^(-2)−z^(-1)+2−z+z^2 and threshold zero. Exchanging the zeroes is feasible with variation 32. Fixing both violates the central capacity despite unchanged coefficient tests.
- Proposition 11.2 needs the stabiliser calculation and the distinction between unrestricted minimum variation and the number of capped minimisers. The independent enumeration fixes the residue-zero row order and enumerates other columns. It tests 573 symmetric systems, 215 without fixed objects, 284,826 candidate permutations, 10,662 admissible permutations and 144 feasible systems. It found no disagreement. The tests cover bounded ranges for periods 3, 5 and 7, not a general proof.
- Rerun python3 audit/strip_inverse.py and python3 audit/enumerate_actions.py and compare with audit/strips.txt and audit/actions.txt. Keep the mathematical proof, finite tests and formal statements distinct. The earlier review was not a complete independent refereeing of every signed identity, lattice match, dissection or algorithmic bound. State clearly what has been checked.

## 7. Editorial and final checks

The PDF here has 86 pages, seven parts, 21 sections and eight appendices. The guide and Appendix H distinguish D for a direct formal statement in the given model, H for additional interface assumptions, P for partial or alternative formalisation, C for computation and W for written reasoning. Preserve the scope qualifications in Section 20. Refine the letters only where the precise declaration supports it.

Keep all 34 bibliography items in order of first citation. The present build has 62 citation links. Its first four keys are Dyson, ASD, Stanton and DC. If citations change, reorder the bibitem blocks to match the first occurrences of the citation keys in the new auxiliary file. Do not sort by author. Preserve one bibliography and one numbering system.

For final editing, work in manuscript/. Update wire-status.tex and Section 20 with verified evidence. Update index.tex and declarations.tsv from the final labels and pages. Build three times with pdflatex -halt-on-error main.tex. From the project root run python3 check-paper.py with PyMuPDF installed. Verify the PDF metadata, internal links, table totals, theorem page references, status categories and appendix navigation. Check for stale count statements and old cross-references in the manuscript. The archive also contains historical records, whose counts must remain dated and identifiable.

Return to Simon a private PDF, the matching editable sources, the Lean projects and final kernel archive, complete declaration and axiom reports, checksums, reproducible tests and a short residual-risk note. If any goal remains open, give the exact failing module, command, error, last successful count and next action. Never describe the entire project as complete solely because the numerical wire count reaches 10,423.
