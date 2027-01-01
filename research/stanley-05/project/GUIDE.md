# Stanley's Problem 5 in Lean 4: three counterexamples

Stanley's Problem 5 (Kalai's conjecture for k = 2) asks whether every 2-fold
acyclic simplicial complex can be partitioned into Boolean intervals [Fᵢ, Gᵢ]
of rank two whose lower ends Fᵢ form a subcomplex. A complex is 2-fold acyclic
when it and the link of every vertex have vanishing reduced homology.

Joseph Doolittle and Bennet Goeckner answered no ("Partitionability and
acyclicity of simplicial complexes", arXiv 1811.08518). Their smallest example,
Ω₃, glues three copies of a 3-dimensional complex Δ along a 3-ball Γ. It has 20
vertices and 99 facets. In the paper, the failure for Ω₃ was checked by a linear
program. Please cite their work for the mathematics.

This project proves, in Lean 4.19.0 with Mathlib, that Ω₃ is a counterexample. It also
proves two new and smaller counterexamples to the question as Stanley asked it, with
lower ends that form a subcomplex. They are not in the paper and have not been peer
reviewed. They bear on the paper's Questions 6.1, 6.2 and 6.3.

## What is proved

* `Stanley05.omega_two_fold K`: Ω₃ is 2-fold acyclic over **every** commutative
  ring `K`, including ℤ and every field.
* `Stanley05.no_rank_two_partition`: the faces of Ω₃ have no partition into
  rank-two Boolean intervals at all, whether or not the lower ends form a
  subcomplex.
* `Stanley05.disproof K`: `¬ Problem5 K` for every commutative ring `K`.
* `Stanley05.no_closed_partition`: if every edge uv of a complex has a vertex x with xu and
  xv in the complex but not xuv, then no partition into rank-two intervals has lower ends
  that form a subcomplex.
* `Stanley05.small_counterexample K`: a complex with 8 vertices, 14 tetrahedra and exactly
  84 faces is 2-fold acyclic over `K` and has no partition of that kind.
* `Stanley05.ball_counterexample K`: the same for a complex with 9 vertices, 17 tetrahedra
  and exactly 100 faces. Its vertices are placed in ℝ³ so that every face is spanned by
  affinely independent points and two faces meet exactly in the convex hull of their
  common vertices. `Stanley05.ballComplex` is the same object as a
  `Geometry.SimplicialComplex` of Mathlib.

Not proved in Lean: that the second small complex is a 3-ball, that both small complexes
have a partition if the lower ends are arbitrary, and that no complex with 7 or fewer
vertices is a counterexample. These were checked by the programs in
[../search](../search/README.md).

The definitions are in `Stanley05/Core.lean`. Faces are finite sets of
vertices, and the chain complex is the augmented simplicial chain complex with
the usual signs. `Acyclic` says every cycle is a boundary.

## How the proof works

1. **Acyclicity by collapsing.** `acyclic_step` proves that one elementary
   collapse (remove a free face σ together with the only face τ containing
   it) preserves acyclicity over any commutative ring. Ω₃ and each of its 20
   vertex links collapse to nothing. Lean checks the 236 steps for Ω₃ and 717
   steps for the links, in chunks of 15 with the face list written out at the
   end of each chunk.
2. **No partition, by weights.** Each of the 472 faces gets weight +1 or −1.
   Every rank-two interval [F, G] has total weight at least 0, but all faces
   together weigh −2. Summing over the intervals of a partition would give a
   number that is both at least 0 and equal to −2. This is a Farkas certificate
   for the linear-programming relaxation, so even fractional partitions are
   ruled out.

3. **The small examples.** `Missing.lean` has the short argument: the interval of ∅ is
   [∅, uv], so no lower end contains u or v, and then xu and xv both lie in the one interval
   that starts at {x}. Lean looks up a suitable x for each of the 27 and 32 edges.
   Acyclicity is again shown by collapsing. In `Embed.lean`, integer planes separate the
   tetrahedra.

Computation runs on sorted lists of natural numbers. The lemmas
`facesCheck_sound` and `acyclic_of_validTo` connect the list checks to the
statements about finite sets.

## Vertex labels

The vertices A–H of Γ are 0–7. Copy c ∈ {0, 1, 2} of Δ adds the vertices I, J,
K, L as 8 + c, 11 + c, 14 + c and 17 + c.

## Reproduce

With elan installed:

```sh
lake exe cache get
lake build
```

The kernel checks take several minutes. Then `lake env lean CheckAll.lean` prints that the
main theorems depend only on `propext`, `Classical.choice` and `Quot.sound`.

## Attribution

Formalisation written by Claude (Anthropic) for Simon Watts's problem
programme, December 2026 and January 2027. Independent review is welcome.
