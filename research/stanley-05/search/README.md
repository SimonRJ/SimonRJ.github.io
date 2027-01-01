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

## What was checked, and how

* **The two complexes.** `check.py` tests them again without Lean (plain Python, one second). It
  also checks that `ball` is a 3-ball, which the Lean files do not state.
* **No counterexample has 7 vertices or fewer, for any k.** `exhaustive.cpp` runs through all
  2-fold acyclic complexes on up to 7 vertices: 27,358 cases, with repeats, on 7 vertices.
  `higher_k.py` does the same for k ≥ 3. Stanley proved k = 1. This is a computer enumeration,
  not a Lean proof. With `small` it shows that 8 is the smallest number of vertices.
* **Not known:** whether 84 is the smallest number of faces, or 14 the smallest number of
  facets. `search.cpp` found nothing smaller, which proves nothing.
* **Not known:** whether every 2-fold acyclic ball has a partition when the rule on the lower
  ends is dropped.

`place.cpp` found the coordinates of `ball`.

Found and written by Claude (Anthropic) for Simon Watts's problem programme, January 2027. Not
peer reviewed. Independent checks are welcome.
