# Kernel checks for a single rectangular cycle type

The theorem `Valley.Rect.grid` covers all 63 pairs with \(16\le r\le24\) and \(2\le s\le8\). It proves unimodality of the actual hook row, all minors in `Through32.Required`, and the strict inequalities in `AllBands.Central`. For the 35 pairs with even length it also proves log-concavity of every consecutive triple of raw counts. These conclusions concern the permutation counts in `OPAC016.lean` and use their original indices. This sample makes no claim about other pairs.

## The computation

For a table of pairs \((j,e)\), each pair represents \(e\) labels of degree \(j\). The multiplicity-\(a\) packed integer for one more pair is
\[
 T'_a=\sum_{b=0}^a c_{j,e}(b)\,B^{bj}T_{a-b},
 \quad
 c_{j,e}(b)=
 \begin{cases}
 \binom{e}{b} & j\text{ odd},\\
 \binom{e+b-1}{b} & j\text{ even}.
 \end{cases}
\]
At \(b=0\) the factor is one, including when \(e=0\). The initial table has \(T_0=1\) and all other entries zero. The base \(B=2^{rs+1}\) works because the final raw coefficient is bounded by the number of subsets of an \(rs\)-element set.

The invariant in `PackedRect.lean` proves for every prefix length \(n\) that
\[
 T_a=\sum_{i<n}e_i B^i+B^n t
\]
for some natural number \(t\), where \(e_i\) is the mathematical coefficient with multiplicity \(a\) for the processed labels. The proof allows arbitrary internal carries. The final bound gives \(e_i<B\) and hence the digit formula. The hook row follows by the exact triangular recurrence \(h_0=e_0\), \(h_{i+1}=e_{i+1}-h_i\).

## Replay and further cases

Build `GroupedAlgorithm` and `OriginalCut` first. Then compile `Rectangle`, `PackedRect`, `RectCheck`, `QuickTable`, and `RectGrid` in that order. Each file prints the axioms of its main theorem. All finite witnesses use `decide +kernel`. For another pair one may use

```lean
import RectGrid
open Valley.Rect
set_option maxHeartbeats 70000000
set_option maxRecDepth 30000

example : Certified 16 3 :=
  sample_sound (by decide) (by decide) (by decide +kernel)
```

The sample checks the two integer midpoint candidates as potential peaks. A false result could mean that the actual peak lies elsewhere. To test an arbitrary peak and a supplied table, use `verified` with a proof that the table equals `table r`. To check just the raw minors, use `raw_LC`.

## Streaming the hook row

Compile `RectStream.lean` after `QuickTable.lean` for a single-pass version that carries just the previous two hook values through the test. The theorem `onePass_eq` proves agreement with `check` on all inputs. `multiplicity16` verifies three additional pairs, \((16,16)\), \((17,16)\), and \((18,16)\), for unimodality, the required minors and all strict central comparisons. Those three additional cases omit the separate raw minor test.
