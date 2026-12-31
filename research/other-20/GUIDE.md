# Other-20: which mixes of plus, zero and minus can a character table have?

Lean 4 proofs of a part of the results, and the paper
([problem page](https://simonrj.github.io/problems/other-20.html),
[explained version](https://simonrj.github.io/read/other-20.html), [paper](paper.pdf)).

Take a row, a column or the whole character table of the symmetric group Sₙ, and count the shares of its positive, zero and
negative entries. Every conjugacy class counts once. Which triples of shares are possible in the limit n → ∞? The problem is
**open**. The paper solves a part of it, and Lean has checked the main theorems of the paper.

## What Lean has checked

| Declaration | Meaning | File |
| --- | --- | --- |
| `SignLaws.odd_column` | at every odd permutation as many irreducible characters are negative as positive | `SignLaws/Balance.lean` |
| `SignLaws.alternating_negative` | for every ε > 0 and all large n, some irreducible representation of the alternating group has a negative trace on more than the share 1 − ε of the classes | `SignLaws/Alternating.lean` |
| `SignLaws.alternating_vanishing` | the same for the trace zero | `SignLaws/Alternating.lean` |
| `SignLaws.every_row_share` | for every 0 ≤ a ≤ 1, every ε > 0 and all large n, some irreducible representation of Sₙ has real traces such that among all classes, among the even classes and among the odd classes the share of negative traces is within ε of a and the share of zeros is below ε | `SignLaws/Full.lean` |
| `SignLaws.every_alternating_share` | for the same a and ε, some irreducible representation of the alternating group with real traces has both properties among its classes | `SignLaws/Full.lean` |
| `SignLaws.edge` | an earlier step: the first statement for all classes and 0 < a < 1 − 1/e, with the rows of other-04 | `SignLaws/Edge.lean` |
| `SignLaws.alternating_edge` | the same for the alternating group | `SignLaws/AltEdge.lean` |
| `SignLaws.Hook.some_zeros` | for 1/2 ≤ β ≤ 1, α < β − 1/2 and all large N there are n between N and 2N and an irreducible representation of Sₙ with real traces that vanish on a share of the classes strictly between α and β | `SignLaws/HookZeros.lean` |
| `SignLaws.Interior.inside` | there is a δ > 0 such that for infinitely many n some irreducible representation of Sₙ has real traces that vanish on at least 1/4 of the classes, are positive on at least the share δ and negative on at least the share δ | `SignLaws/Interior.lean` |
| `SignLaws.wreath_zeros` | for every finite group G, every ε > 0 and all large n, some irreducible representation of the wreath product G ≀ Sₙ has the trace 0 on more than the share 1 − ε of the classes. For G = {±1} this is the Weyl group of type B | `SignLaws/WreathZero.lean` |
| `SignLaws.even_signed_zeros` | the same for the signed permutations with an even number of minus signs, the Weyl group of type D | `SignLaws/WreathZero.lean` |
| `SignLaws.every_wreath_share` | for every finite group G, every 0 ≤ a ≤ 1, every ε > 0 and all large n, some irreducible representation of the wreath product G ≀ Sₙ has real traces, a share of negative traces within ε of a and a share of zeros below ε | `SignLaws/EvenSigned.lean` |
| `SignLaws.every_even_signed_share` | the same for the Weyl group of type D | `SignLaws/EvenSigned.lean` |
| `SignLaws.odd_long_column` | if k(n) is odd and k(n)·π/√(6n) → κ > 0, then for every ε > 0 and all large n, at every cycle of length k(n) in Sₙ the share of positive irreducible characters is within ε of (1 + e^(−κ))/2, the share of negative ones within ε of (1 − e^(−κ))/2, and the share of zeros is below ε | `SignLaws/LongColumn.lean` |
| `SignLaws.even_long_column` | if k(n) is even, s = √(6n)/π and k(n)/s − log s − log log s → b, then the share of zeros tends to P = exp(−e^(−b)), and the shares of both signs tend to (1 − P)/2 | `SignLaws/LongEven.lean` |
| `SignLaws.column_segment` | for 0 ≤ a ≤ 1/2, every ε > 0 and all large n, some column of the table of Sₙ is within ε of the shares (1 − a, 0, a) | `SignLaws/ColumnLimits.lean` |
| `SignLaws.column_zero_segment` | for 0 ≤ P ≤ 1 the same for the shares ((1 − P)/2, P, (1 − P)/2) | `SignLaws/ColumnLimits.lean` |
| `SignLaws.shape_cumulants` | the free cumulants of the limit shape vanish for odd index and are positive for even index | `SignLaws/ShapeCumulants.lean` |
| `SignLaws.Shape.generating` | the content moments of the limit shape are the coefficients of the asymptotic expansion of log w − ψ(1/2 + w), where ψ is the logarithmic derivative of the Gamma function | `SignLaws/ShapeCumulants.lean` |
| `SignLaws.short_columns` | for a fixed list ρ of cycle lengths ≥ 2, every ε > 0 and all large n, at every permutation in Sₙ with the cycles ρ and fixed points the shares of positive, negative and zero irreducible characters are within ε of 1 − ν, ν and 0. Here ν is the probability that a product of jointly normal variables, one factor for each even part of ρ, is negative | `SignLaws/FixColumn.lean` |
| `SignLaws.odd_short_columns` | if all parts of ρ are odd, the share of positive characters tends to 1 | `SignLaws/FixColumn.lean` |
| `SignLaws.two_even_columns` | if exactly two parts a ≠ b of ρ are even, ν = 1/2 − arcsin(κ)/π with the correlation κ of the two variables | `SignLaws/FixArcsin.lean` |
| `SignLaws.Master.master_formula` | the size and the sign of the entries in the rows that consist of a core, any number of clusters below it and possibly a last part one, at admissible columns with convergent multiplicities | `SignLaws/MasterFormula.lean` |
| `SignLaws.Master.admissible_share` | for every number c ≥ 1 of colours almost all c-tuples of partitions of total size n give an admissible column. For c = 1 these are the partitions of n | `SignLaws/MasterShare.lean` |
| `SignLaws.Fix.joint_exists` | the normal variables with the covariance used in `short_columns` exist | `SignLaws/FixGauss.lean` |

None of them has a further hypothesis. All statements except those on columns and the master formula use only notions of Mathlib. The statements on columns also use
`SignLaws.Irr`, the set of irreducible complex characters, defined at the top of `SignLaws/Balance.lean`. `shape_cumulants` and
`Shape.generating` use the moments `mom` of the limit shape (`SignLaws/ShapeArea.lean`) and its free cumulants `cum` (`SignLaws/ShapeCumulants.lean`).
`short_columns` uses `Fix.Joint` (`SignLaws/FixGauss.lean`): the given variables are measurable and have the characteristic function of a normal law with the covariances `Fix.cov`.

`every_row_share` is Theorem 1.1 of the paper with all its parts, and `every_alternating_share` is Theorem 1.2 for the alternating groups. For
a < 1 − 1/e they use the rows of [other-04](../other-04), for larger a the rows with two clusters of [other-03](../other-03).
The formal proof for the second kind of rows is not the one in the paper. The files `Average`, `Circle`, `Generic`, `Isolated`, `Levels`,
`Move`, `Phase`, `SignCount` and `Swap` show that the share of negative entries takes values close to every number between
1/2 and 1 when the clusters change. Section 10 of the paper describes the idea.

`wreath_zeros`, `even_signed_zeros`, `every_wreath_share` and `every_even_signed_share` are Theorem 1.2 for the other groups. A class of
G ≀ Sₙ is a tuple of partitions, one for each class of G. For this the estimates of other-04 and other-03 are now proved for partitions
with any number of colours. The files:

| File | Content |
| --- | --- |
| `ColourTests`, `ColourMass`, `ColourWindow`, `ColourRatio`, `ColourRegular`, `ColourSupply`, `ColourFew`, `ColourRare` | almost all tuples of partitions satisfy the conditions of the estimates |
| `ColourLaw`, `ColourCount` | the common limit law of the numbers of parts, from an exact count |
| `ColourCentral`, `ColourGamma` | the rows without clusters, and the mean of several exponential variables |
| `ColourRows` | every share for every number of colours |
| `WreathShares`, `EvenSigned` | from tuples to the classes of the two families of groups |

`some_zeros` is Theorem 1.6 of the paper, with its complete proof. `SignLaws/HookCoeff.lean` treats the hook characters: their
recursion, their mirror symmetry and the fact that each of them belongs to an irreducible representation.

`inside` is Theorem 1.8 of the paper: some limit of rows lies inside the triangle of all sign laws. The formal proof is not the one in
Section 9.5. It is shorter and uses the following files.

| File | Content |
| --- | --- |
| `DivisorRate`, `BarrierStep`, `Line` | p(N) ≤ C exp(α(N − n)/√n) p(n) for all N and all large n |
| `Block` | the numbers of parts of different sizes in a random partition, compared with independent variables |
| `Denominators`, `Cosum` | a bounded sum over the multiples of a real number, and a one-sided bound for a double cosine sum |
| `Sup` | for almost all partitions the product of all \|1 − y^m\|, m a part, is at most exp(C√n) for every y on the unit circle |
| `HookGen` | the generating function of the hooks, and a formula for their values after adding parts 1 and 2 |
| `Blaschke`, `Alternate` | a bounded function on a half-plane with many zeros is small, and so is a sum with a regular sign pattern |
| `Interior` | the choice of the hooks, the counting argument and the final theorem |

`odd_long_column` and `even_long_column` are Theorem 1.4 of the paper, and the two segments are Corollary 1.5. The files:

| File | Content |
| --- | --- |
| `LongCoefficient`, `LongBeads`, `LongIrr` | the character values at one cycle as sums over the hooks, in terms of beads |
| `LongTilt`, `LongLaw`, `LongDev` | the beads compared with independent positions; almost all partitions are close to the mean |
| `LongRatio`, `LongMove`, `LongEnds`, `LongIndep` | ratios of partition numbers, and the beads and holes near the two ends |
| `LongGap`, `LongWeight`, `LongLead` | the hook at the outermost bead or hole is larger than all others together |
| `LongSum`, `LongMain`, `LongWin`, `LongFit`, `LongCount`, `LongColumn` | the probability of each sign for odd cycles |
| `LongCore`, `LongScale` | the number of the hooks of a given length, and the probability that there is none |
| `LongPairs`, `LongEven` | one hook dominates also for long even cycles |
| `ColumnLimits` | the two segments |

`shape_cumulants` and `Shape.generating` are Theorem 1.3(iii) of the paper. `mom j` is (j − 1) times the integral of (x − y)^(j − 2) over the
region below the limit curve e^(−αx) + e^(−αy) = 1, and `cum k` is −1/(k − 1) times the coefficient of 1/z in G(z)^(−(k − 1)), where
log(z G(z)) is the sum of all `mom j`/z^j. The proof of the positivity is not the one in the paper. The files:

| File | Content |
| --- | --- |
| `ShapeLaw`, `ShapePsi` | the logistic law, and the mean of log(w + iX), which is ψ(1/2 + w), up to the line Re w = −1/2 |
| `ShapeCurve` | the curve on which its imaginary part is π/2, and a function that increases along it |
| `ShapeAsym`, `ShapePos`, `ShapeSign` | the expansion at infinity, and the sign of the coefficient of 1/w |
| `ShapeArea`, `ShapeCumulants` | the moments of the limit shape as integrals over its area, and the final theorems |

`short_columns` is Theorem 1.3(ii) of the paper. The covariance `Fix.cov k l` is the covariance of Q_k(X/α)/√α and Q_l(X/α)/√α for one variable X
with the logistic distribution, where Q_k is the polynomial part of G(z)^(−k). This is formula (7.5′) of the paper. The files:

| File | Content |
| --- | --- |
| `FixCoefficient`, `FixSeries`, `FixPoly`, `FixWeight` | the character values at several cycles as polynomials in the centred power sums of the beads |
| `FixLimit` | the leading part of these polynomials: free cumulants for odd cycles, linear statistics for even ones |
| `FixRiemann`, `FixChar`, `FixInvert`, `FixNormal` | the central limit theorem for the beads of a random partition |
| `FixWeak`, `FixGauss` | from characteristic functions to probabilities, and the normal variables |
| `FixShare`, `FixColumn`, `FixArcsin` | the limits of the shares, the final theorems, and two even cycles |

`master_formula` is Theorem 3.1 of the paper. In the statement a cluster is a `Part` with the numbers q, m, g, the saddle a and the cosine u of its
angle. `Fits` says that there is an admissible path for q with this saddle and angle and that the Gegenbauer value `gegen m g u` is not zero.
`Admissible` lists the conditions on the columns: at least 2d parts one, the good set of the core estimates after deleting d − 1 of them, and
convergent multiplicities. `coreValue` is the character value of the core after deleting d parts one, `rowValue` the one of the whole row, and
`goal` is the number r_* of the paper. The number of colours is the field `count` of the class `Hopkins.Palette`. `Hopkins.Palette.one` and `Colours.palette c`
are its instances. The files:

| File | Content |
| --- | --- |
| `MasterLaurent`, `MasterKernel`, `MasterOne` | the added parts and the last part one are integrated out exactly |
| `MasterFar`, `MasterSeries`, `MasterNear` | the integral over the added parts when the nodes of the core are far apart and when they are close together |
| `MasterCore`, `MasterJoin` | the core for every ratio below one, and the comparison of both sides |
| `MasterCell`, `MasterLocal`, `MasterGauss` | the integral is cut into cells, with a limit in each cell and a Gegenbauer value in the balanced ones |
| `MasterCluster`, `MasterChain`, `MasterStack`, `MasterCouple` | one cluster, then several clusters, then the coupling with the core |
| `MasterFormula`, `MasterShare` | the final theorem, and the share of the admissible columns |

## What Lean has not checked

The lemmas and propositions of the paper are not formalised one by one, because the formal proofs often take another way. The remarks, the
simulations and the numerical values are not verified.
The limit (1/4, 1/2, 1/4) for the rows of the self-conjugate hooks is a conjecture. Nobody has proved it.
`inside` gives a limit inside the triangle, with at least 1/4 zeros and a positive share of both signs, but not its place.

The rows come from [other-03](../other-03) and [other-04](../other-04), which use [opac-038](../opac-038).

## The paper

*Sign laws in the character tables of the symmetric groups: a partial answer*, Simon Watts, 31 December 2026 ([PDF](paper.pdf),
[TeX source](paper.tex); 29 pages). The TeX source is one file with the references inside. It compiles with pdfLaTeX and
needs no other file. Section 10 says which statements are checked in Lean and which are not.

## Check it yourself

Lean 4.19.0 and Mathlib 4.19.0. Keep the folder next to `other-03`, `other-04` and `opac-038`, as in this repository.

```sh
lake exe cache get
lake build
lake env lean CheckAll.lean
lake env lean --run CheckReplay.lean modules.txt
```

The last command sends every definition and proof between Mathlib and these theorems through the Lean kernel again.
Its result is saved in `kernel-replay.txt`, and the axiom report in `axioms.txt`. The theorems depend only on
`propext`, `Classical.choice` and `Quot.sound`.

**Status.** Checked by Lean on 31 December 2026. Not peer reviewed.
