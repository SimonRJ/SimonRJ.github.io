window.PAPER = {
 "id": "stanley-20",
 "x": {
  "shuffles22": {
   "kind": "Example",
   "head": "Find all six orders without breaking either chain.",
   "say": "Keep 1 before 2 and 3 before 4. In the order 3, 1, 4, 2 there are two descents, from 3 to 1 and from 4 to 2. In 1, 3, 2, 4 there is just one. Choosing two slots for the first list gives six possible shuffles.",
   "viz": "shuffles22"
  },
  "descent": {
   "kind": "Example",
   "head": "Where does each order step down?",
   "say": "Keep 1 before 2 and 3 before 4. In the order 3, 1, 4, 2 there are two descents, from 3 to 1 and from 4 to 2. In 1, 3, 2, 4 there is just one. Choosing two slots for the first list gives six possible shuffles.",
   "viz": "descent"
  },
  "hasse": {
   "kind": "Example",
   "head": "Which pairs can swap places?",
   "say": "Keep 1 before 2 and 3 before 4. In the order 3, 1, 4, 2 there are two descents, from 3 to 1 and from 4 to 2. In 1, 3, 2, 4 there is just one. Choosing two slots for the first list gives six possible shuffles.",
   "viz": "hasse"
  },
  "eulerian3": {
   "kind": "Example",
   "head": "Compare with three labels free of restrictions.",
   "say": "Give a shuffle with $d$ descents the weight $t^d$. One shuffle has no drops, four have one, and one has two. Their sum is $1+4t+t^2$. Its zeros are $-2\\pm\\sqrt{3}$, both real. Substituting $t=1$ gives six, a check on our count.",
   "viz": "eulerian3"
  },
  "tops": {
   "kind": "Example",
   "head": "Lengthen the two lists.",
   "say": "Give a shuffle with $d$ descents the weight $t^d$. One shuffle has no drops, four have one, and one has two. Their sum is $1+4t+t^2$. Its zeros are $-2\\pm\\sqrt{3}$, both real. Substituting $t=1$ gives six, a check on our count.",
   "viz": "tops"
  },
  "lower": {
   "kind": "Example",
   "head": "What changes when one more comparison is required?",
   "say": "Give a shuffle with $d$ descents the weight $t^d$. One shuffle has no drops, four have one, and one has two. Their sum is $1+4t+t^2$. Its zeros are $-2\\pm\\sqrt{3}$, both real. Substituting $t=1$ gives six, a check on our count.",
   "viz": "lower"
  },
  "grid": {
   "kind": "Example",
   "head": "Find a cell with a nonzero count of nonreal roots.",
   "say": "A partial order specifies which items must precede others. The Neggers–Stanley conjecture asked whether the descent polynomial for the permitted orders always has only real zeros. Petter Brändén found labelled examples with nonreal zeros. Real coefficients force those zeros to occur in conjugate pairs, one above and one below the real axis.",
   "viz": "grid"
  },
  "motion": {
   "kind": "Example",
   "head": "Watch a conjugate pair as the chain lengths change.",
   "say": "A partial order specifies which items must precede others. The Neggers–Stanley conjecture asked whether the descent polynomial for the permitted orders always has only real zeros. Petter Brändén found labelled examples with nonreal zeros. Real coefficients force those zeros to occur in conjugate pairs, one above and one below the real axis.",
   "viz": "motion"
  },
  "limit": {
   "kind": "Example",
   "head": "Trace the passage from finite examples to a limit.",
   "say": "The diagrams show finite computations. A limiting argument can say more. After rescaling the variable, compare a family of polynomials with a function whose zeros are better understood. A zero separated from the real axis can force nearby nonreal zeros in sufficiently large members of the family. The original paper supplies the convergence argument.",
   "viz": "limit"
  },
  "bessel": {
   "kind": "Example",
   "head": "Explore the oscillations of a Bessel function.",
   "say": "The diagrams show finite computations. A limiting argument can say more. After rescaling the variable, compare a family of polynomials with a function whose zeros are better understood. A zero separated from the real axis can force nearby nonreal zeros in sufficiently large members of the family. The original paper supplies the convergence argument.",
   "viz": "bessel"
  }
 },
 "roadmap": [
  [
   "shuffles22",
   "Make six shuffles",
   "Count the drops"
  ],
  [
   "eulerian3",
   "Turn counts into a polynomial",
   "Test a small case"
  ],
  [
   "grid",
   "Hunt for a counterexample",
   "Look off the real axis"
  ],
  [
   "limit",
   "Separate evidence from proof",
   "Use a limit"
  ]
 ],
 "glossary": [
  [
   "d",
   "Number of descents in an order",
   "descent"
  ],
  [
   "t",
   "Polynomial variable",
   "eulerian3"
  ],
  [
   "m,n",
   "Lengths of the two chains",
   "grid"
  ]
 ],
 "visualAliases": {
  "shuffles22": "shuffles22",
  "descent": "descent",
  "hasse": "hasse",
  "eulerian3": "eulerian3",
  "tops": "tops",
  "lower": "lower",
  "grid": "grid",
  "motion": "motion",
  "limit": "limit",
  "bessel": "bessel"
 },
 "intro": "<h2 class=\"p-head\">Try an experiment</h2><div class=\"p-say\">Choose a numbered activity. Make a prediction before moving the controls, then compare your result with the explanation.</div>"
};
