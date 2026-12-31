# Changes since the 8,869 draft

**Manuscript**
1. Stored-wire table and text. All 10,423 wires are checked. The method and final declarations are described (Section 20.1).
2. Abstract. The stored tables are now listed among the formal results.
3. Theorem 15.3 (ordinary crank) and Corollary 14.3 (rank variation) move from P to D, since crankSharp and rankSharp state them in full for reflected actions, which is their scope.
4. Theorem 14.1 (Dyson rank) stays P. Section 20.2 now explains why.
5. Assistance disclosure. It now mentions the shared-step proofs and the independent checks.
6. Reproduction note for the new stored-wire build.
7. Declaration index. Pages refreshed and five stored-wire rows added.

No theorem statement, proof, author line or bibliography entry was changed.

**Scripts**
1. optimization/anc/partition/replay.sh, one-line fix.
2. verify.sh, audit/readback.py and audit/ledger.py now use the complete stored-wire archive.

**Public release, 23 December 2026**
1. The draft labels were replaced by "Preprint" and a short availability and licence paragraph was added.
2. The signed project received a lakefile, a licence file and a README. No Lean source changed.

**Version 2, 24 December 2026**
1. Section 2.1 has a new paragraph, "Independent work", on the solution by Li, Lin and Zang (arXiv:2612.39290v1).
2. Their preprint is reference [9]. Later references move up by one, to 35 in all.
3. The title page and footers carry the version and date.

No theorem statement or proof was changed. Lean files are unchanged. Version 1 is at commit 16fec95.
