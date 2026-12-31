Start with anc/signed/GUIDE.md, the project that proves the two cycle theorems. The dated notes below were written while the wire tables were still being checked. All of them have since been verified (see ../audit/STATUS.md). References to a private revision or review copy are historical.

# OPAC-001 • construction • 22 December 2026

The change is confined to the executable hybrid construction and its documentation. Section 11 and the entry for Theorem 10.1 in the claim ledger replace the old partial-correctness qualification. For a fresh targeted proof check with Lean 4.37.1 run

    cd anc
    bash check-total.sh
    LEAN_PATH=.:signed lean --run drivers/RunCycle.lean 5 next 9
    LEAN_PATH=.:signed lean --run drivers/RunCycle.lean 5 prev 2 1 1 1 1 1 1 1

The two outputs are [2,1,1,1,1,1,1,1] and [9]. The first numeral is the modulus. After next or prev give the rows of the input partition in weakly decreasing order.

The proof in HybridTotal.lean applies to all admissible sizes in both progressions. The starting partition of each cancellation walk is inactive. Every later start is active, and each has a unique predecessor along the walk. The seen list is therefore duplicate-free and maps injectively into the partitions of n. This proves that the budget is sufficient. The evaluator uses the easy upper bound from positive compositions and does not construct that list. Runtime may still be substantial because the bound does not control the cost of the signed transfer itself.

The universal evaluator uses no stored wire table. For optional native tests, run bash native-total.sh from anc immediately after the targeted build in a fresh extraction. It needs leanc and Python 3. This proof does not certify the 10,423 outstanding stored wires, Python semantics or generating functions outside the stated truncation. Files in audit/total document this revision. Other audit logs are historical.

# Construction project • Simon Watts
Run sha256sum -c SHA256SUMS from this directory before rebuilding. Run pdflatex main.tex three times with a full TeX Live installation. The figure PDFs must stay alongside main.tex.

Use Linux, Python 3.10+, Bash and Lean 4.37.1 including leanchecker. From anc run these commands, keeping the two Lean search paths separate.

    bash signed/verify.sh
    bash grid/verify.sh
    bash check.sh
    bash wires/verify.sh
    python3 check_strips.py
    python3 density.py
    python3 strips.py 5 9

The last command computes the successor of the one-row partition of 9. Each following argument after the modulus is one part, in descending order. The signed build leaves its compiled files in place for this driver. The signed walk can be slow.

The signed build includes the driver. The second build covers the boundary action. check.sh replays 47 strip, coverage, trace and example files with a search path that includes signed. wires/verify.sh checks the stored wire tables of sizes 4, 9 and 14 and is the slowest step. Give it a number of workers, for example bash wires/verify.sh 4, if about 2 GB of memory is free for each. See the current logs in audit. At the top level read Hybrid.lean and the Statement predicate in signed/DirectMain.lean. The hybrid definition uses classical choice and the Python reference implementation is checked separately. The finite action laws are formal. Corollary.lean proves the exponential estimate and uniform rational endpoint inequalities for Corollary 10.2. It includes the two mean limits. RealCuts.lean proves the limit for positive real cuts via the supremum definition of powers. No real-analysis library is used.

In strip-check.txt only rows ending in signed run the actual fallback. Other rows substitute an independent residue matching to isolate the extension argument. density.txt uses aggregate counts for measurement only.

The supplied vector figures can be regenerated with python3 figures.py from this directory using Matplotlib. They are included so that the LaTeX build does not require Python. The theorem index in claims.tsv points to relevant declarations, including conditional results. It is not a certificate that all prose and examples have formal counterparts.

## Verification record

The preceding version was rebuilt from extracted sources with Lean 4.37.1. Each proof group has a declaration scan in audit. The evidence concerns the formal statements and their dependencies. Driver and reporting files are counted separately.

To reproduce the additional scan build both projects in scratch directories. Also run LEAN_PATH=. python3 build.py InverseRoute WordSize DirectStep OrderedPath QuotientCost Blocks Worked in the optimization directory. In the codecs directory run LEAN_PATH=.:../partition:../optimal bash build-local.sh. Then run bash anc/engine/verify.sh from the second paper’s root. Keep the module search order in that script since the two projects share some file names. Run python3 /path/to/compare_declarations.py /path/to/A /path/to/B from an empty output folder. It writes AuditAll.lean in each scratch group and eight declaration tables. Do this after all other tests.

## Partition counts, stored tables and the executable strip rule · 22 December 2026

This section supersedes the earlier note on residual hook counts and the strip counts in the historical EndToEnd audit.

**Partition counts.** ResidualPopulation.lean proves residualPopulation: for h = 2 or 3, n < 1024 and n < (d+1)^2, the residual coefficient is the number of partitions of n without a selected block. TotalPopulation.lean proves totalPopulation: the unrestricted coefficient is the number of all partitions of n, the empty one included. PopulationShares.lean combines them in coverage and states the six rows of the coverage table as partitions54, partitions254, partitions504, partitions75, partitions355 and partitions705. All are bounded by n < 1024. No all-degree series identity is claimed in Lean.

**Stored tables.** WireIndex.lean defines the index order, the direction and the reflection of a packed table, and the predicate Agrees. The files wires/Wire*.lean prove Agrees row by row for sizes 4, 9 and 14. generate.py wrote them from edges.txt and is not trusted, since the kernel evaluates the signed map for every wire. Sizes 19 and 24, and size 5 for p = 7, are compared by a compiled program only, drivers/WireTest.lean. See audit/wires.log. One wire of size 5 passes 8 GB of memory in the kernel, so python3 generate.py 5 1 writes files that a large machine may be able to check.

**Traces.** TraceWalk.lean and TraceMap.lean prove that a completed traced query returns the signed transfer, its inverse or the full turn, for any table that satisfies Agrees. AccessTrace.lean proves the recorded access counts from the traces of the stored tables at sizes 4, 5, 9 and 14. Sizes 19 and 24 are compared by drivers/AccessTest.lean. See audit/access.log.

**Executable strip rule.** HybridTotal.lean proves that HybridRun.lean always returns a value on a valid partition when each transfer has at least (parts n).length steps and the supplied transfers satisfy Transfers. The function evaluate uses the signed transfers directly and the safe budget 2^(n-1). Run LEAN_PATH=.:signed lean --run drivers/TotalCheck.lean from anc after building. Earlier logs in audit refer to the preceding version. See audit/total for the new dependency rebuild and replay. strips.py is separate Python code. hybrid_check.py compares it with the Lean evaluator, using the output of drivers/HybridDump.lean. See audit/hybrid-check.log. check_strips.py substitutes an independent residue matching for the signed fallback except in rows ending in signed, and measurement_reference.py reads the stored wires instead of calling the signed walk. Both are tests.

To run a driver from anc use LEAN_PATH=.:signed lean -s262144 --run drivers/HybridDump.lean 9 and pass the saved output to python3 hybrid_check.py. drivers/WireTest.lean and drivers/AccessTest.lean take a size, a part and the number of parts, or a size, a log and a side. Compile them for sizes 19 and 24.

**Manuscript arithmetic.** audit/manuscript_checks.py recomputes the residue tables, the boundary table, Example 7.3, the round sizes and the access table without Lean. Run python3 manuscript_checks.py ../anc from audit.

**Logs of this build.** In audit, verify-signed.log, verify-grid.log and check.log are the output of the three build scripts on a fresh copy of these sources. build-summary.txt is a second build of the same 177 modules by a parallel runner that uses the same commands. wire-certificates.log records the compile and replay of the 59 files in wires, run file by file with the commands of wires/verify.sh. environment.txt gives the toolchain. The slow part is size 14, so allow about three hours of processor time for wires, less with several workers.

claims.tsv has 145 links. audit/links-*.txt holds the printed type and axioms of each linked declaration. claim-ledger.tsv gives the status of each numbered item and display.
