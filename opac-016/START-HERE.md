# OPAC-016: project folder

This folder holds everything from the v16 checkpoint plus the tools to keep working on it: the proof notes, the Lean 4 project, the numerical certificates and the independent checks from 17 December 2026.

## Where things stand

- **The question.** Fix a cycle type. Do the counts of permutations with descent set exactly {1, …, k} rise and then fall as k increases? The status is open. The notes give an AI-written candidate argument that no expert has reviewed yet.
- **What Lean proves.** `CoreStep.allTypesBlocks` in `BlockMoments.lean` proves the real question `Valley.Problem`, **given four hypotheses**. The build is clean: there is no `sorry` and only Lean's three standard axioms are used. This was confirmed by a rebuild from scratch.
- **What Lean doesn't prove yet.** The four hypotheses below. They contain most of the mathematics.

| Lean hypothesis | Content | Written source | Difficulty |
| --- | --- | --- | --- |
| `est` (`BlockConditions`) | Central estimates (A)–(C), single-block moments, midpoint inequality | Core, Dense, Sparse, Far, Moments, Midpoint notes | Very hard: explicit Fourier analysis |
| `one` (`Singles16`) | Every single block with r ≥ 17, s ≥ 41 and rs > 6144 is unimodal | Parts XIII–XIV | Very hard |
| `small` | Every partition without such a block | Parts I–XV | Very hard |
| `pieces` (`Factors`) | `tp`: log-concave ordinary rows. `five`: the fives kernel. `odd`: odd-block products | Parts III, XV, odd-products note | `five` is easy (see `next/`). The rest is medium to hard. |

Suggested order: first have an expert review the analytic notes, then do `five`, then `odd` and `tp`, then the analytic inputs.

## Where to work

**vscode.dev** is fine for reading and editing files, but it can't run Lean or Python. To check your work there are two options.

1. **GitHub Actions (automatic).** `.github/workflows/opac-016-lean.yml`, at the top of the repository, runs on every push that changes this folder. It downloads prebuilt mathlib, builds all 135 modules, runs `scripts/check_axioms.py`, and reruns the fast certificates. The result appears under the repository's Actions tab.
2. **GitHub Codespaces (interactive).** On github.com, choose Code → Codespaces → ⋯ → New with options, and pick the "OPAC-016 Lean" configuration. `.devcontainer/opac-016/`, at the top of the repository, opens this folder and installs Lean, the Lean VS Code extension and the Python tools, and downloads mathlib. After about 10 minutes you get live Lean goals in the editor. The free Codespaces hours are limited, so stop the codespace when you're done.

## Commands (in a Codespace or on any machine with elan)

    lake exe cache get                    # prebuilt mathlib (do this once)
    python3 scripts/check_axioms.py       # build everything and check the axiom report
    python3 scripts/replay_fast.py        # rerun the fast numerical certificates
    lake env lean next/FiveTarget.lean    # the next Lean target (contains one sorry)
    cd independent-checks && python3 model.py   # coefficient model against brute force

The full midpoint computation (`cd mid && bash replay.sh`) needs about 11 CPU-hours and GMP.

## Map of the folder

- `OPAC016-Candidate-v16.pdf`: the combined notes for Part XVI. Read pages 2–4 first.
- `*.lean`, `lakefile.toml`, `lean-toolchain`, `lake-manifest.json`: the Lean project (Lean 4.19.0, mathlib v4.19.0).
- `lean.log`: the reference axiom report (575 entries).
- `tail/`, `joint/`, `dense/`, `sparse/`, `mult/`, `mid/`, `insert/`, `ends/`: the notes' sources and their certificate scripts.
- `prior/`: Parts I–XV (`Earlier-Notes.pdf`) and the v15 archive.
- `independent-checks/`: the 17 December review (`REVIEW.md`) and its scripts.
- `next/`: the stated next Lean target and a quick evaluation.
- `scripts/`: the build checker, the certificate replay and the Codespace setup.
- `README.md`: the original v16 readme.

## Not yet included

The later work from the chat in your screenshots, on the shorter route for partitions without large blocks, isn't here. Add those files once you can export them.
