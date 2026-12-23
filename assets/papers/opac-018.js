window.PAPER = {
  "id": "opac-018",
  "intro": "<h2 class=\"p-head\">Try the diamond</h2><p class=\"p-say\">Select the first example to move the boundary. Each part of this guide opens a diagram you can adjust.</p>",
  "roadmap": [
    [
      "gauge",
      "A shadow",
      "Why 1.5?"
    ],
    [
      "front",
      "The question",
      "Which shape grows?"
    ],
    [
      "orbit",
      "Symmetry",
      "Use a midpoint"
    ],
    [
      "dual",
      "Coordinates",
      "Read one direction"
    ],
    [
      "integer",
      "Arithmetic",
      "Why integers matter"
    ],
    [
      "angle",
      "The bound",
      "Why less than two?"
    ]
  ],
  "glossary": [
    [
      "\\Phi",
      "The original collection of roots",
      "front"
    ],
    [
      "U",
      "The chosen subspace",
      "front"
    ],
    [
      "\\kappa",
      "The enlargement factor",
      "gauge"
    ],
    [
      "s",
      "A nonnegative integer coefficient",
      "integer"
    ],
    [
      "\\theta",
      "Angle from an outside root to the subspace",
      "angle"
    ]
  ],
  "x": {
    "gauge": {
      "kind": "Example",
      "head": "How far must the diamond grow?",
      "say": "Move the scale slider from 1 to 1.5. The dot first touches the boundary at 1.5. This picture is a two-dimensional view of a projection in the root system $D_4$, with $u=x+y$ and $v=z$ on the slice $x=y$.",
      "viz": "gauge"
    },
    "front": {
      "kind": "Definition",
      "head": "Compare two shapes in the same space",
      "say": "The scale is measured from the origin in every direction at once. The second shape uses the roots in the subspace. Cutting the original polytope with a plane need not give that same shape.",
      "viz": "angle"
    },
    "orbit": {
      "kind": "Idea",
      "head": "Why averaging helps",
      "say": "Give a root and its reflection equal weight. Their midpoint lands on the mirror. Averaging over a group of reflections can cancel several directions at once while staying inside the polytope.",
      "viz": "orbit"
    },
    "dual": {
      "kind": "Idea",
      "head": "Turn geometry into coordinates",
      "say": "Change the angle between the basis vectors. Each dual vector stays perpendicular to the other basis vector. For an obtuse basis angle, the dual angle is acute, so the cross term in a squared length is positive.",
      "viz": "dual"
    },
    "integer": {
      "kind": "Idea",
      "head": "The useful gap between zero and one",
      "say": "Try 0.5, then 1 and 2. Squaring halves 0.5, leaves 1 alone and doubles 2. Having no integer strictly between 0 and 1 rules out the troublesome case.",
      "viz": "integer"
    },
    "angle": {
      "kind": "Conclusion",
      "head": "One scale covers every tip",
      "say": "At 30° the upper bound is 1.5. At 45° it is 1. A small positive angle brings the bound close to 2. The argument gives a scale for each fixed system and subspace, without claiming the same gap from 2 for every system.",
      "viz": "angle"
    }
  }
};
