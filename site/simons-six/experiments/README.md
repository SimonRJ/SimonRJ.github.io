# Simon’s Six · Experimental notes

Simon Watts · AI-assisted research · 21 December 2026

[Full prior-work review and attribution](https://simonrj.github.io/simons-six/literature/). SS-01 extends Miller’s Conjecture 3. SS-02 proposes a cut size in the programme of Smith, Smith and Tian.

These proposals were developed with AI assistance. They have not been formally verified, peer reviewed, or cleared for priority. The references below are nearby results, not sources claiming these conjectures. Exact enumerations are subject to implementation errors. The two simulations are exploratory and do not certify uniform sampling.

## 1. Character-table signs

For fixed positive integers r and s, sample an ordered r-tuple of distinct rows and an independent ordered s-tuple of distinct columns uniformly from the ordinary irreducible character table of the symmetric group S_n. Columns have equal weight, regardless of class size. Condition on all rs entries being nonzero.

**Prediction.** Each prescribed r × s array of signs occurs with limiting probability 2^(−rs).

This asks about typical submatrices. It allows exceptionally biased rows such as those relevant to OPAC-038. The zero-density question is separate.

**Exact test.** The Murnaghan–Nakayama recursion on beta sets computes the tables. Each column has its squared norm checked against the centralizer order. The program counts the four joint sign types of columns at each row pair, forms ordered pairs of distinct columns, then includes both row orders. The 16 frequencies use the two columns as successive base-four digits with alphabet (++,+−,−+,−−).

| n | Admissible ordered rectangles | Least frequency | Greatest frequency | Total variation from uniform |
|---|---:|---:|---:|---:|
| 10 | 735,724 | 3.9694% | 10.8133% | 0.11716 |
| 20 | 29,550,496,348 | 5.6145% | 7.4025% | 0.02921 |
| 30 | 212,424,005,996,468 | 6.0416% | 6.5634% | 0.00849 |

**A useful reduction.** Suppose the fraction of nonzeros stays bounded below by a positive constant. In that case it suffices to show that the *mean product of the four signs* in an admissible 2 × 2 rectangle tends to zero. Here is the argument.

Let B have entries sign(character), taking sign(0) = 0, and put D = |B|. First sample all indices with replacement. Repeated indices have probability o(1) since the table dimension tends to infinity. Let Q be the expected product of B on the four corners of a 2 × 2 rectangle. The proposed mean-product bound implies Q = o(1). Also Q is nonnegative, being the mean square of a pairwise row correlation. By two applications of Cauchy–Schwarz,

    |E B(i,j) f(i) g(j)| ≤ Q^(1/4)

for all real f,g bounded by one in absolute value. Indeed, first square and average out i to get an upper bound E_{j,k} g(j)g(k) E_i B(i,j)B(i,k). Squaring once more gives at most Q.

For a desired pattern of signs ε, expand the product of (D + ε B)/2 over its positions. Every term containing B has absolute expectation at most Q^(1/4) before the common scaling. Freeze all indices except the row and column of one B to obtain the displayed inequality. The all-D term is the probability of admissibility times 2^(−rs). Admissibility has probability at least (E D)^(rs) by applying Jensen first to the s columns and then to the r rows. Thus dividing and removing repetitions is legitimate. This argument is conditional on the nonzero-density lower bound. It does not prove the required cancellation.

Nearby work — [Peluse and Soundararajan on zeros](https://arxiv.org/abs/2603.28510) and [Hopkins's question](https://mathoverflow.net/questions/420865).

## 2. Tree reconstruction from one cut size

For an unlabelled tree T on n ≥ 4 vertices, remove k = floor(n/3) edges in every possible way. For each choice sort the component sizes. Keep the multiset of those lists, including repetitions.

**Prediction.** Trees with identical multisets are isomorphic.

The full U-polynomial of a tree supplies all cut sizes. A positive answer would imply Stanley's tree-distinguishing conjecture. The fraction 1/3 is an empirically chosen point away from both ends. No optimality of that fraction is claimed.

**Exact finite separation.** For each tree, assign a fixed 64-bit weight to each possible component size. Sum the products of component weights over all k-edge cuts modulo 2^64. Rooted dynamic programming keeps track of the component containing the root separately. Generate trees at centroids and order the halves in the two-centroid case. Equal multisets must have equal evaluation, so different evaluations certify different multisets. A repeated evaluation would demand further checking. All 9,114,282 trees of orders 4 through 22 passed, with comparison within each order.

**A nearby failure.** Join two hubs by an edge. Attach pendant paths of lengths (4,2) to one and (1,1) to the other. Compare with lengths (3,1) at both hubs. These are different 10-vertex trees. All 126 four-edge cuts give identical histograms, while three-edge cuts of type (1,1,2,6) occur 21 versus 20 times. Thus floor((n−1)/2) cannot replace the chosen cut size.

Nearby work — [Aliste-Prieto, de Mier and Zamora on restricted U-polynomials](https://arxiv.org/abs/2002.08186).

## 3. Disjoint balanced comparisons

In a finite partially ordered set let m be the number of minimal elements. In a uniformly random ordering respecting the partial order, a pair is balanced if either order has probability at least 1/3.

**Prediction.** At least floor(m/2) pairwise vertex-disjoint balanced pairs exist. All comparisons use the original probability distribution. The pairs may involve nonminimal elements. Applying the assertion to the dual would also allow m to be the larger of the numbers of minimal and maximal elements.

**Sharpness.** Antichains attain the bound. For m = 2r, put 2r−1 incomparable elements below a chain of r elements, and add an isolated x. Insert x uniformly into the 3r gaps of an extension of the remaining elements. Its probability of preceding any fixed bottom element is 1/3. The probability that the first chain element precedes x is also 1/3, and is smaller for later chain elements. With a stricter threshold only pairs within the bottom antichain qualify, giving at most r−1 disjoint pairs.

**Exact test.** Through nine elements, the algorithm enumerates predecessor masks in nondecreasing order. Every poset admits such a labelling by picking a currently available element of smallest mask. A newly available element has the latest bit set, so its mask is larger. Repetitions are possible. At n = 9 the program checks 2,119,104 representations. For each ideal S, the number of extensions passing from S to S plus j equals the prefix count times the number of continuations. Sum these products for S containing i to count extensions placing i before j. Maximum matching is computed by branching. The output gives minimum numbers of balanced pairs and minimum matching sizes separately by m.

**A nearby failure.** Replacing m by width fails on the seven-element poset in contrast.py. There is a four-element antichain, but the graph of balanced pairs is just a triangle and isolated vertices.

Nearby work — [The 1/3–2/3 Conjecture by Early Prefixes and Conditional Insertion](https://www.stevenheilman.org/~heilman/papers/one_third_two_third.pdf), a manuscript on the single-pair question.

## 4. The Price of Repetition

**Question.** Can a fixed number of empty kites per repeat suffice to make an aperiodic tile repeat on every board of side 4, 8, 12, 20, 32, …?

**Exact rules.** Choose n² hexagons with centres C(i,j) = (3i, √3(i+2j)), with i and j taken modulo n. These coordinates have nearest-neighbour spacing 2√3, and the hexagons have radius 2. A kite (i,j,k) joins the centre to the midpoints of the two sides incident to corner k and to that corner, whose angle is kπ/3 from the positive horizontal. The base hat consists of

    (0,0,0) (0,0,1) (0,0,4) (0,0,5)
    (1,-1,1) (1,-1,2) (1,0,3) (1,0,4).

The allowed placements apply an optional reflection (i,j,k) → (i,−i−j,−k), then r sixth-turns (i,j,k) → (−j,i+j,k+1), then translation by (a,b). Reduce the first two coordinates modulo n and the last modulo 6. Each placement is a set of eight distinct kites. The packing number P(n) is the maximum size of a pairwise disjoint subfamily. D(n) = 6n² − 8P(n). With F₁ = F₂ = 1 and F_{k+2} = F_{k+1} + F_k, the proposed conjecture is that D(4F_k) is bounded independently of k ≥ 2.

**Baseline.** Unfold any perfect packing of this torus and repeat by the two period vectors. This contradicts the [aperiodic monotile theorem](https://arxiv.org/abs/2303.10798) of Smith, Myers, Kaplan and Goodman-Strauss. On even boards the area congruence therefore forces D(n) ≥ 8. Perfect infinite hat tilings exist, so discarding all hats crossing the boundary of an n by n patch gives the elementary bound D(n) = O(n).

**A partial result derived for this problem.** Conditional only on the cited tiling construction, D(4F_k) = o(F_k). Here is the argument, which has not been formally verified.

1. Normalise spacing to one and rotate the centre lattice to L = ℤ[ξ] with ξ = exp(πi/3). Write φ = (1+√5)/2 and u = φ²+ξ. By equation (1) and Proposition 3.4 of [Labbé and Selinger, 2026](https://arxiv.org/pdf/2604.20964), a generic phase x on ℂ/(uL) supplies a perfect tiling. The label at z ∈ L is the colour of x+z in a fixed partition, encoding no hat or one of twelve orientations anchored at z.
2. Set n = 4F_k. Using ξ² = ξ−1 gives 4/u = 1+(1−ξ)/φ². Hence n/u differs from the lattice point F_k+(1−ξ)F_{k−2} by (1−ξ)(F_k/φ²−F_{k−2}), which tends to zero by the Fibonacci recurrence or Binet formula (F₀ = 0). Multiplication by ξ preserves L. Both n and nξ thus tend to zero modulo uL.
3. Choose x uniformly on the phase torus. Keep the labels on 0 ≤ i,j < n and repeat these anchor instructions periodically. Each kite reads only a fixed finite neighbourhood of anchors. Except within a fixed distance of the two seams its coverage stays exactly one. For each of the O(n) seam kites, each required anchor has been shifted by n(a+bξ) for one of finitely many fixed integer pairs (a,b). The probability of a changed label is o(1), uniformly in position, by translation invariance and the null boundary of the partition. Equivalently, use continuity of translations in L¹ on each of the thirteen indicator functions. The union bound and linearity of expectation give o(n) kites with coverage different from one. Independence is unnecessary.
4. Pick a phase no worse than the mean. Delete all hats incident to any multiply covered kite, respecting the repetition. At most 16 placements meet any one kite, since there are 12n² placements of eight kites and the grid symmetries act transitively on the 6n² kites. Each deletion uncovers at most eight kites. The resulting packing has o(n) vacancies.

The estimate allows an unbounded number of gaps, for example logarithmic growth. The boundaries in the coding include fractal curves. No linear rate for the area of their shrinking neighbourhoods has been assumed.

**Check the data.** Run python3 hats.py with assertions enabled. In hats.json the placement number is ((6m+r)n+a)n+b, where m is the reflection flag. The script checks the outline against [Kaplan’s coordinates](https://github.com/isohedral/hatviz/blob/main/geometry.js), regenerates the placements and checks every listed packing. The two sharp examples use 11 hats out of a possible 12 by area at n=4 and 47 out of 48 at n=8. For n=6, hat_search.cpp exhaustively rules out 26 hats by branching on a kite with fewest remaining options. Any nonempty packing may be moved to contain placement 0 by a symmetry, and each branch either covers the chosen kite with a compatible hat or leaves it empty. Together with the 25-hat witness this gives D(6)=16. The 106-hat witness at n=12 proves only D(12) ≤ 16. The reference results are in results/hats.txt and results/hat_search.txt.

## 5. Giant components in a random Latin square

Choose a uniformly random labelled Latin square of order n. Each row is a permutation from columns to symbols. Connect rows i,j precisely when the permutation taking each symbol in i to the symbol in the same column in j is one cycle of length n. Write C1 ≥ C2 ≥ C3 for the largest component sizes, extending by zero when needed. Let ρ be the positive solution of ρ = 1 − exp(−eρ), with e Euler's number. It is about 0.9174007.

**Prediction.** In probability, (C1,C2,C3)/n tends to (ρ,0,0) along even n and to (ρ/2,ρ/2,0) along odd n.

An n-cycle has sign (−1)^(n−1), so edges must cross the two permutation sign classes for even order and remain within them for odd order. A recent preprint gives expected edge count asymptotic to en/2. A Poisson branching process of mean e motivates ρ. Neither the edge count nor parity proves the connectivity prediction.

**Simulation only.** Generate rows by successive matchings and make random cycle switches with the three coordinate roles rotated. Output columns are order, sample count, mean first three component fractions, mean degree and isolated fraction. At 160 the largest component averaged 0.9198. At 161 the largest two together averaged 0.9155, individually 0.4979 and 0.4176. Ordering finite components creates a bias, and these figures do not establish equal limiting sizes. Observations are dependent and no mixing time is certified.

Nearby work — [Hamiltonian Row Cycles in Almost Every Random Latin Square](https://hexagonmath.org/pdf/2612.04133v1).

## 6. Local offsets in nonattacking queens

Choose a uniformly random placement of n nonattacking queens on an ordinary n × n board. Rotations and reflections count as separate placements when distinct. For integers 1 ≤ a < b, let X(a,b) count unordered pairs whose absolute coordinate differences are (a,b) or (b,a). Let M_n be the expected number of occupied squares in common between two independent uniform placements. Equivalently M_n is the sum of squared single-square occupancy probabilities.

**Prediction.** M_n tends to a finite M and for every fixed finite collection of distinct offset types the X(a,b) converge jointly to independent Poisson variables, each of mean 4M.

The factor four comes from the eight oriented displacements modulo reversal. For a fixed shift the macroscopic positions coincide in the limit. Replacing the probability of joint occupancy by the product of nearby individual probabilities suggests the overlap constant. This replacement at lattice scale needs proof. The conjecture would imply that the limiting fraction avoiding all k selected moves equals exp(−4kM).

**Exact and exploratory tests.** Both programs use (1,2), (1,3), (2,3), (1,4) in that order. The exact program counts all solutions through order 16 starting at 8, using reflection for even orders. Its output gives n, solution count, 4M_n, then for each move the zero fraction, mean and variance, followed by the fraction avoiding both first moves. At 16 the four means range from 3.42 to 4.09, so finite-size effects are substantial. The walk attempts random two- and three-row permutations, accepting legal placements. The two sample halves estimate overlap using cross-products of square frequencies. It reports covariance for the first two move types. At order 240 the four empirical means range from 3.991 to 4.158 and the overlap estimate multiplied by four is 4.109. Mixing, independence of samples and convergence have not been established. Board sizes in the simulation are multiples of six. Other residue classes deserve independent testing.

Nearby work — [Michael Simkin, The number of n-queens configurations](https://arxiv.org/abs/2107.13460).

## Reproduce the checks

Run `sh reproduce.sh` on a 64-bit Linux system with a recent GNU C++17 compiler and Python 3. Leave assertions enabled. No network access or extra data is required. The script writes executables and logs in run/. Reference logs are in results/. The larger exact checks can take several minutes and require substantial memory. To shorten the tree search, use a smaller integer in place of 22. The simulation seeds are fixed, but the standard library can affect random shuffles. The scripts are research prototypes with fixed size bounds.
