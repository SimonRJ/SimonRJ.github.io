# OPAC-001 · Section 9 · Ferrers boundary cycles

Run the following commands in anc/grid. The proof and both figures appear in the full manuscript. This build is independent of the ordered-port build in the sibling signed directory.

## Reproduce the proof

Use Lean 4.37.1 as specified by `lean-toolchain`. The recorded check was run on Linux x86-64. In a fresh extraction, with Bash and the matching `lean` and `leanchecker` on PATH, run

```bash
bash verify.sh
```

The script compiles every module in `modules` in dependency order, replays each using Lean's kernel checker, checks both lists of module names, runs the axiom and dependency audit, compares the six example cycles to the recorded output and runs the two illustrated CLI cycles. The script raises the process stack limit, sets Lean's search path to this directory and uses two threads. No network access is required with Lean installed.

The archived logs are `replay.txt`, `audit.txt` and `examples.txt`. A rerun writes `local-replay.txt`, `local-audit.txt` and `local-examples.txt`. For the proof and replay only, use `bash check.sh`. No compiled objects are distributed.

## Apply the rule

After the build, from the same directory run

```bash
export LEAN_PATH="$PWD"
lean -s262144 --run Run.lean forward 5 7 2
lean -s262144 --run Run.lean backward 5 2 2 2 1 1 1
lean -s262144 --run Run.lean cycle 7 4 4 4
```

Supply a mode, a modulus and all row lengths in weakly decreasing order. Area is inferred. The first example gives the shape [2, 2, 2, 1, 1, 1]. The next recovers [7, 2]. The last prints a seven-cycle starting from [4, 4, 4]. The driver rejects invalid inputs. The exposed Lean functions are total on lists. Their guarantees apply to partitions of the indicated size in one of the two progressions.

## Formal statements

Import `GridResults` and open `OPAC.Grid`. All unqualified Lean names in the next table are relative to this namespace.

| File | Declarations | Scope |
| --- | --- | --- |
| GridMain.lean | OPAC5, OPAC7, direct, between | All sizes, full cycle laws and separate transfers between any two residues |
| Ferrers.lean | ferrers, once, mirrorInverse | Unique occurrence per residue and the equality J f J = backward |
| AllSteps.lean | Laws, effect, additive, iterateEq, fromTotals | Exact predicate, composition of jumps and exact period |
| GridCycle.lean | Prog, byTable, push, pull, jump, forward, backward | Progressions and executable action |
| Paths.lean, GridState.lean, DP.lean | enc, dec, advance, DP.table, DP.capEq | Boundary validity, encoding and correctness of tabulation |
| Boundary.lean, Transport.lean, MapLaws.lean | send, transport, transfer | One-input sweep and proof of invertibility from equal totals |
| GridMass.lean, GridUnique.lean, GridResults.lean | overlap, forkError, characterization, forced | Exact prefix pairing counts and uniqueness for the chosen directions of rounding |
| GridInversion.lean, ShapeInversion.lean, GridResults.lean | inversion, inversionBeyondFirst, notSorted | A lexicographic inversion for every admissible area at least nine |
| Obstruction.lean, GridCases.lean | Obstruction.five, Obstruction.seven | No simultaneous fixed separate keys for all distinct raw transfers at (5,14) and (7,12) |
| GridCost.lean, GridBits.lean | Work.tableSize, Work.sendWork, Bits.tableBits, Bits.cornerBits | Integer slots, sweep costs and bit bounds |
| SmallOrbit.lean | Sample.orbit5, Sample.orbit7, Sample.nineCounts | All illustrated arrows, ranks, residues and the hand example's prefix counts checked by the kernel |

The theorem signatures are

```lean
theorem OPAC5 (k : Nat) : Laws 5 (5*k+4)
theorem OPAC7 (k : Nat) : Laws 7 (7*k+5)
```

These are statements, with proof terms in GridMain.lean. The predicate `Laws` quantifies over every positive nonincreasing list of rows of the given area. It asserts validity and area for the forward and reverse maps, the successor rank law, both inverse laws, all iterate residues, return after p steps, no earlier positive return and f J f = J. The theorem `ferrers` also proves J f J = backward directly and states unique occurrence for every residue.

## Proof boundary

The separate counting proof uses `OPAC.Dissect.zero5` and `OPAC.Dissect.zero7`. The chain through `GridUniform.lean`, `PureBalance.lean` and `GridMain.lean` identifies the dissection coefficient at doubled area with the difference from residue zero, proves that difference is zero and discharges the equal-root-count hypothesis. The finite lists and signed identities in this proof never enter the forward or reverse map. The method does rely on equidistribution. It is not an independent bijective proof of that input.

The algorithm uses exact aggregate counts for boundary completions. No auxiliary copy labels, recursive cancellation, global matching search or listing of partitions is used to compute an image. It is global in the information it uses. It need not alter only a small region of the diagram. It depends on the boundary encoding and rounding rule. The coherent action uses residue-zero representatives. The obstruction for the raw transfers does not apply to that action. No claim of novelty, uniqueness among all bijections or bounded local cell movement follows from these Lean theorems.

## Audit

The recorded clean check covers 68 proof modules. The final audit counts 3,419 declarations including 2,553 theorem constants and generated helpers. These numbers are compiler-level counts. There are no project axioms. Only propext, Classical.choice and Quot.sound occur in the axiom closure. The audit inspects the transitive dependency graph of types and bodies for the four operations forward, backward, jump and transport. It finds 64 project declarations in 11 modules. The report lists them all. The proof-only definitions parts, enumP, mass, cap and cross and the old walk operations execute, prefixWalk and follow are excluded from those dependencies. Grid.walk reads a finite boundary prefix.

The CLI, audit utility, example-printing harness, shell scripts, prose, diagrams, compiler and runtime are outside the 68-module mathematical proof. The two pictured cycles and numerical trace have their own Lean theorems. The cost results count mathematical operations and bound operand sizes. They are not wall-clock or memory-allocation guarantees.

