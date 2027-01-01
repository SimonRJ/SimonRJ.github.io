# Smaller counterexamples to Stanley's Problem 5

Here `k = 2`, and the lower ends of the intervals must form a subcomplex, as Stanley asked.

| Complex | Vertices | Tetrahedra | Faces | Lean |
| --- | --- | --- | --- | --- |
| `small` | 8 | 14 | 84 | `Stanley05.small_counterexample` |
| `ball`, in ℝ³ with straight tetrahedra | 9 | 17 | 100 | `Stanley05.ball_counterexample` |
| Ω₃ of Doolittle and Goeckner | 20 | 99 | 472 | `Stanley05.disproof` |

Ω₃ has no partition into rank-two intervals at all. The two small complexes have one,
but never with lower ends that form a subcomplex. So they are smaller counterexamples to
the conjecture as stated. They do not replace Ω₃ for the stronger statement.

## The proof

**Lemma.** Suppose every edge uv lies in an empty triangle: some vertex x is joined to u and
to v, but xuv is not a face. Then there is no partition of the wanted kind.

*Proof.* The interval that contains ∅ is [∅, uv] for an edge uv. So u and v are not lower
ends. The lower ends form a subcomplex, so no lower end contains u or v. Take x for this
edge. The edge xu lies in an interval whose lower end is contained in xu, does not contain u
and is not ∅. So it is {x}. The same holds for xv. Only one interval starts at {x}, so its
upper end contains x, u and v. Then xuv is a face, a contradiction. ∎

`check.py` prints a suitable x for each of the 27 edges of `small` and the 32 edges of `ball`.

## Every dimension and every k

*Cones.* Add a new vertex and join it to everything. This turns a k-fold acyclic complex into a
(k+1)-fold acyclic one. If every edge of the old complex lies in an empty triangle, then no
iterated cone has a partition with closed lower ends either, for the matching rank: the top of
the interval of ∅ still contains an edge uv of the old complex, and the argument above works
with the same x. A cone over a ball in ℝᵈ is a ball in ℝᵈ⁺¹. So for every d ≥ 3 there is a
d-ball in ℝᵈ that is a counterexample, with k = d − 1.

*Partitionable complexes.* If a k-fold acyclic complex is partitionable (for example shellable),
then the h-numbers above d − k are 0, where d is the size of the facets. So every interval
[R(F), F] has rank at least k and splits into intervals of rank k. Such complexes therefore
always have a partition if the lower ends are arbitrary.

These two arguments are not in the Lean files.

## What was checked, and how

* **The two complexes.** `check.py` tests them again without Lean (plain Python, one second). It
  also checks that `ball` is a 3-ball, which the Lean files do not state.
* **No counterexample has 7 vertices or fewer, for any k.** `exhaustive.cpp` runs through all
  2-fold acyclic complexes on up to 7 vertices: 27,358 cases, with repeats, on 7 vertices.
  `higher_k.py` does the same for k ≥ 3. Stanley proved k = 1. This is a computer enumeration,
  not a Lean proof. With `small` it shows that 8 is the smallest number of vertices.
* **The same once more.** `second_enumeration.cpp` and `second_check.py` repeat this for all k
  with other code: 16,353 cases on 7 vertices, no counterexample.
* **Cones.** `cones.py` confirms k = 2, 3, 4 with a SAT solver.
* **Shellings.** `shelling.py` prints a shelling of both complexes.
* **Yang's balls.** Yirong Yang (arXiv:2612.45827, December 2026) found balls that are not
  partitionable. `yang_balls.py` shows that the three explicit ones are 2-fold acyclic and do
  have a partition into rank-two intervals.
* **Not known:** whether 84 is the smallest number of faces, or 14 the smallest number of
  facets. `search.cpp` found nothing smaller, which proves nothing.
* **Not known:** whether every 2-fold acyclic ball has a partition when the rule on the lower
  ends is dropped.

`place.cpp` found the coordinates of `ball`.

Found and written by Claude (Anthropic) for Simon Watts's problem programme, January 2027. Not
peer reviewed. Independent checks are welcome.
