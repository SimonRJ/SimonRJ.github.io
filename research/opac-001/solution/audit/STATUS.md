# Verification record · 23 December 2026

| Component | Result in this review (Lean 4.37.1, fresh extraction) |
|---|---|
| Stored wires, sizes 5, 19, 24 | 10,423 of 10,423. 2,117 modules compiled and replayed from source |
| Signed walks, strips, total evaluator, Ferrers | Scripts passed |
| Optimality, 51 modules | Script passed |
| Partition, rank, crank, cores, 402 modules | All compiled and all replayed. Extras passed |
| Codecs, engine, alignment | Scripts passed |
| Older 850 wires, sizes 4, 9, 14 | All 59 modules passed. Five size-14 files ran out of memory with two workers and passed when run alone |
| Declaration types | Every listed declaration read back. Only propext, Classical.choice and Quot.sound occur |
| Independent mathematical checks | Six new scripts passed. See independent/ |

These components were run as separate steps, not as one run of the root verify.sh. Two scripts needed help. replay.sh in anc/partition read a second loop in verifyUniversal.sh and tried to replay a source file name after all 402 modules had passed. Its one-line fix is included, and the later optimisation steps were then run one at a time. The older 850 wires were run with two workers by an equivalent script that kept finished files.
