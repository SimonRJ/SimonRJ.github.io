# OPAC-001 · Research handover

**This folder is an earlier checkpoint.** The finished paper and the complete verification, with all 10,423 wires, are in [solution/](../solution/).

**Simon Watts · 23 December 2026 · Working draft**

[Read the paper](OPAC-001-Unified-Draft-8869.pdf) · [Claude handover](OPAC-001-Claude-Handover.md) · [Technical review](audit/REVIEW.md) · [Lean declaration index](manuscript/declarations.tsv) · [Pending addresses](progress/pending-8908.tsv)

Start with this page. The handover and the 86-page PDF are preserved at the 8,869 checkpoint. The newer verification files below supersede their queue counts. References in the paper follow first citation order. This repository is public. The private-draft labels in the archived documents identify their original review stage. The full audit remains open.

## Resume with the compiled proofs

Use Linux x86-64, Lean and leanchecker **4.37.1**, Bash, GNU core utilities and Python 3.10+ available as both python and python3. The 79 parts of the compiled cache (316 MB) are kept in the history of this repository and not in this folder, because every file here is published with the website. The commands below fetch them. No LFS download is required. Allow several GB of working space.

```bash
git clone --depth 1 https://github.com/SimonRJ/simonrj.github.io.git
cd simonrj.github.io
git fetch --depth 1 origin 300fb77f43d7e73bc90535c76217bdf042cdb4b6
git archive FETCH_HEAD OPAC-001/cache | tar -x -C research/opac-001
cd research/opac-001/OPAC-001
export ELAN_TOOLCHAIN=leanprover/lean4:v4.37.1
lean --version
bash restore.sh
cd work
bash continue-wires.sh
bash freeze-wires.sh
```

The restore script joins the original project and cache ZIPs, checks their SHA-256 hashes, runs the supplied preparation script and adds 37 further verified ports and their dependencies. **Preparation has already run when restore.sh finishes.** Do not repeat prepare-wires.sh. On resuming an existing checkout, keep work/ and run the continuation script from there. The script deliberately refuses to replace work/. Back it up before switching machines, since Git ignores that directory.

The tested restore reports 8,871 individual checks before the extra files are overlaid and 8,908 afterwards. It found 270 remaining shared modules. These are reused across addresses. Do not count them as wires. To see the queue without starting verification, run this from OPAC-001/ after restoring.

```bash
(cd work/cert && export LEAN_PATH=.:signed LEAN_NUM_THREADS=1 && python3 ../queue-status.py)
```

To read or edit the full sources without the compiled cache, run `bash restore.sh --source-only` in a fresh checkout. This extracts work/ and checks the source archive without invoking Lean. The browsable [manuscript](manuscript/main.tex) and [audit](audit/) are copies from that archive. Use one working copy for edits. If resuming on an incompatible system, prepare from source as described in the handover.

## Verification record

| Size | Modulus | Stored | Checked | Pending |
|---:|---:|---:|---:|---:|
| 5 | 7 | 98 | 98 | 0 |
| 19 | 5 | 2,450 | 2,376 | 74 |
| 24 | 5 | 7,875 | 6,434 | 1,441 |
| **Total** | | **10,423** | **8,908** | **1,515** |

[Updated ledger](progress/OPAC-001-Wires-8908.tsv) · [Lean aggregate](progress/Progress8908.lean) · [Compiler report](progress/Progress8908.log) · [Replay report](progress/Progress8908.replay)

The 8,908 figure combines the earlier record for 6,881 addresses with 2,027 additional kernel proofs. The new aggregate compiled and passed leanchecker after restoration. Its count theorem takes the prior batch with its exact mask as a hypothesis. The generated [Current.lean](progress/Current.lean) instantiates that hypothesis. A clean combined replay is still required. The ledger excludes 140 initial addresses within the total. Another 850 older examples are outside the total.

The incremental archive is a restart aid. For final verification, rebuild from source in a clean directory and check all three table statements. Keep the current manuscript's scope qualifications until the remaining checks and the end-to-end replay succeed. See the [detailed instructions](OPAC-001-Claude-Handover.md) for the memory fixes, verification order, mathematical review and remaining work.

## Files and provenance

- [Original ledger](OPAC-001-Wires-8869.tsv) and [original pending set](pending-8869.tsv) match the PDF.
- `project/` holds the original OPAC-001-Claude-Project-8869.zip in numbered parts. It includes both Lean projects, baseline and kernel archives, the editable paper, review, tests, scripts and evidence.
- `cache/`, once fetched as above, holds the original OPAC-001-Resume-8869.zip in numbered parts.
- `increments/` holds the additional proofs and cache entries. [Archive digests](ARCHIVES.sha256) cover all three reconstructed archives.
- `progress/` contains the later checkpoint outputs. To reproduce its kernel ZIP, run `python checkpoint.py` from work/cert with the environment above and a large stack before processing more addresses. Checkpoint files inside that ZIP correspond to the new count.
