# Residual risk · 23 December 2026

**Checked by the Lean kernel.** The cycle laws at 5k+4 and 7k+5, the optimality criterion, the ordinary crank bounds for k at least 1, and every stored wire, within the formal models described in Section 20.

**Not established by Lean.**
1. The translation between the prose and the formal definitions. The headline statements were read against the paper in this review. The 445-row index was not refereed line by line.
2. Items marked P, H, C or W. In particular Theorem 14.1 also covers rank actions that are not reversed by conjugation. For those the unit-step lower bound is the written argument, since the Lean bound assumes reversal.
3. Python programs, running times and machine code.
4. Novelty and priority.

**Independent checks are finite.** The scripts in audit/independent test ranges of sizes or series orders. They found no disagreement and do not replace proofs.

**Trust base.** Lean and leanchecker 4.37.1 share one kernel. The replay is a separate process, not a separate implementation. A second kernel implementation has not been run.

**Reproduction.** The edited root verify.sh has not been run from start to finish as a single command. Its components passed separately.

**References.** The arXiv records or texts behind the cited BMR, BGRT, Ji-Zang, Xiong and Garvan results were consulted through a web summary tool. The publisher page for the 2026 Armstrong article could not be opened, so its journal details need a manual check. Other bibliography entries were not rechecked.

**Release.** The paper is a preprint under CC BY 4.0. It has no DOI and has not been refereed.
