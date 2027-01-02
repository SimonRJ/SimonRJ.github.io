// Built by research/tools/lean_summaries.py. Edit the entries there.
window.LEAN_SUMMARIES = {
"opac-001": {
"theorem": "OPAC5",
"also": [
{
"name": "OPAC7",
"file": "DirectMain.lean",
"line": 49
}
],
"file": "DirectMain.lean",
"label": "Theorem 1.1 of the preprint",
"setup": [
"A partition $\\lambda$ of $n$ writes $n$ as a sum of positive whole numbers, largest first. Its rank is its largest part minus its number of parts, and $\\lambda^{\\mathsf T}$ is its conjugate (rows and columns swapped).",
"Take $p=5$ and $n=5k+4$, or $p=7$ and $n=7k+5$, for any $k\\ge0$. Lean builds a rule $f$ that turns each partition of $n$ into another partition of $n$."
],
"maths": "For every partition $\\lambda$ of $n$: $$\\operatorname{rank}\\big(f^{\\,j}(\\lambda)\\big)\\equiv\\operatorname{rank}(\\lambda)+j\\pmod p\\quad(j\\ge0),$$ $$f^{\\,p}(\\lambda)=\\lambda,\\qquad f^{\\,j}(\\lambda)\\ne\\lambda\\quad(0<j<p),\\qquad f\\big(f(\\lambda)^{\\mathsf T}\\big)=\\lambda^{\\mathsf T}.$$",
"proved": [
"The rule works for every size $n=5k+4$ and every size $n=7k+5$.",
"Each step raises the rank by one modulo $p$, and every partition returns after exactly $p$ steps.",
"Repeating the rule $p-1$ times undoes one step.",
"Swapping rows and columns reverses the rule: $f\\big(f(\\lambda)^{\\mathsf T}\\big)=\\lambda^{\\mathsf T}$."
],
"outside": [
"The files shown are the signed construction. The boundary rule, the strip rule and the optimality results have separate projects in the repository."
],
"line": 48,
"code": "def Statement (p n : Nat) (f : Shape → Shape) :=\n  ∀ x ∈ parts n,\n    f x ∈ parts n ∧\n    (∀ k : Nat, rankMod p (iterate f x k)=(rankMod p x+k)%p) ∧\n    iterate f x p=x ∧ (∀ k, 0<k → k<p → iterate f x k≠x) ∧\n    f (iterate f x (p-1))=x ∧ iterate f (f x) (p-1)=x ∧\n    f (conjugate (f x))=conjugate x\n\ntheorem OPAC5 (k : Nat) : Statement 5 (5*k+4) (turn5 k)\n\ntheorem OPAC7 (k : Nat) : Statement 7 (7*k+5) (turn7 k)"
},
"opac-005": {
"theorem": "opac005_fixed_bg_rank",
"also": [
{
"name": "opac005_unrestricted",
"file": "Opac005/Main.lean",
"line": 697
}
],
"file": "Opac005/Main.lean",
"label": "Main theorem, one BG-rank at a time",
"setup": [
"For a partition $\\lambda$, write $\\operatorname{cc}(\\lambda)$ for its 5-core crank and $\\operatorname{BG}(\\lambda)$ for its BG-rank.",
"Collect the partitions of $5n+4$ with BG-rank $j$ into one polynomial: $$K_{n,j}(z)=\\sum_{\\substack{\\lambda\\vdash 5n+4\\\\ \\operatorname{BG}(\\lambda)=j}}z^{\\operatorname{cc}(\\lambda)}.$$"
],
"maths": "For every $n\\ge0$ and every integer $j$, $$K_{n,j}(z)=(1+z+z^2+z^3+z^4)\\,H_{n,j}(z),$$ where $H_{n,j}$ is a Laurent polynomial with whole-number coefficients, none of them negative.",
"proved": [
"The division works for each fixed BG-rank.",
"It also works for all partitions of $5n+4$ together."
],
"outside": [
"The proof follows Xiong’s §§2–4. The sharper nine-factor results in §§5–6 lie outside its scope."
],
"line": 664,
"code": "theorem opac005_fixed_bg_rank (n : ℕ) (j : ℤ) :\n    ∃ H : LaurentPolynomial ℤ,\n      fiveCyclotomic * H = crankPoly n j ∧ IsNonnegLaurent H"
},
"opac-006": {
"theorem": "opac006",
"file": "ChipFiring/Opac006.lean",
"label": "Klivans–Liscio, Theorem 3.13",
"setup": [
"Put $4k+3$ chips, numbered $0,1,\\ldots,4k+2$, at position $0$ on a number line. A move picks three chips at one position. The smallest number steps left, the largest steps right and the middle chip stays.",
"Moves stop when no position holds three chips. Write $\\operatorname{pos}(x)$ for the place where chip $x$ ends."
],
"maths": "Whatever moves were chosen, $$x\\le y\\ \\Longrightarrow\\ \\operatorname{pos}(x)\\le\\operatorname{pos}(y),$$ and each chip has one fixed finishing place: $$\\operatorname{pos}(x)=\\begin{cases}\\lfloor (x+1)/2\\rfloor-(k+1)&\\text{if }x\\le 2k+1,\\\\[2pt] \\lfloor (x+2)/2\\rfloor-(k+1)&\\text{if }x>2k+1.\\end{cases}$$",
"proved": [
"Every way of firing the chips ends in the same sorted arrangement.",
"Each chip’s final position is given by a formula.",
"Firing always stops, with an explicit limit on the number of moves."
],
"line": 27,
"code": "theorem opac006 {k : ℕ} (S : MoveSeq k)\n    (hterm : ∀ i, MoveSeq.count (S.pos S.T) i ≤ 2) :\n    (∀ x, S.pos S.T x = finalSite k (groupIndex x)) ∧\n    (∀ x y : Label k, x ≤ y → S.pos S.T x ≤ S.pos S.T y) ∧\n    S.T ≤ ∑ i ∈ Finset.Icc (-(k : ℤ) - 1) ((k : ℤ) + 1),\n      odometer k i",
"also": []
},
"opac-007": {
"theorem": "opac007",
"file": "ChipFiring/Main.lean",
"label": "Klivans–Liscio, Theorem 3.2 with r = 2",
"setup": [
"Put $4m$ chips, numbered $0,1,\\ldots,4m-1$, at position $0$ on a number line. A move picks four chips at one position. The two smallest numbers step left and the two largest step right.",
"Moves stop when no position holds four chips. Write $\\operatorname{pos}(x)$ for the place where chip $x$ ends."
],
"maths": "Whatever moves were chosen, $$x\\le y\\ \\Longrightarrow\\ \\operatorname{pos}(x)\\le\\operatorname{pos}(y),$$ and with $q=\\lfloor x/2\\rfloor$, $$\\operatorname{pos}(x)=\\begin{cases}q-m&\\text{if }q<m,\\\\ q-m+1&\\text{if }q\\ge m.\\end{cases}$$",
"proved": [
"Every way of firing the chips ends in the same sorted arrangement.",
"Each chip’s final position is given by a formula.",
"Firing always stops, with an explicit limit on the number of moves."
],
"line": 293,
"code": "theorem opac007 (S : MoveSeq m)\n    (hterm : ∀ i, MoveSeq.count (S.pos S.T) i ≤ 3) :\n    (∀ x, S.pos S.T x = finalSite m (pairIndex x)) ∧\n    ∀ x y : Label m, x ≤ y → S.pos S.T x ≤ S.pos S.T y",
"also": []
},
"opac-009": {
"theorem": "opac009",
"also": [
{
"name": "opac009_whiteExtreme_iff_nested",
"file": "SchurCone/Opac009.lean",
"line": 48
}
],
"file": "SchurCone/Opac009.lean",
"label": "White’s Conjecture 3, in both directions",
"setup": [
"Take a finite collection $A$ of partitions with at most two parts, of total size $N\\ge1$. Multiply their Schur polynomials to get $s_A$.",
"The cone $C_N$ holds every sum $\\sum_B c_B\\,s_B$ with $c_B\\ge0$ over such collections $B$. The collection $A$ is nested if no two of its members interlace."
],
"maths": "$$s_A\\text{ spans an extreme ray of }C_N\\iff A\\text{ is nested}.$$",
"proved": [
"Both directions of White’s nesting criterion.",
"Repeated members are allowed, so the parts do not have to be different.",
"White’s own wording too: $s_A$ is not a positive combination of the other products exactly when $A$ is nested."
],
"outside": [
"The cone here uses partitions with at most two parts. The three-row question is OPAC-010."
],
"line": 69,
"code": "theorem opac009 {N : ℕ} (hN : 1 ≤ N) {A : Multiset Factor}\n    (hdegA : totalDegree A = N) :\n    ExtremeRay N A ↔ Nested A"
},
"opac-012": {
"theorem": "opac012_coeffNonneg",
"file": "lean/OPAC012/Main.lean",
"label": "The Lewis–Morales case",
"setup": [
"Write $[m]!_q=[1]_q[2]_q\\cdots[m]_q$, where $[j]_q=1+q+\\cdots+q^{j-1}$."
],
"maths": "For every $n\\ge0$, every coefficient of $$\\sum_{i=0}^{n}(-1)^i\\binom{n}{i}\\,[2n-i]!_q$$ is zero or positive.",
"proved": [
"The statement above, for every n.",
"The same for $\\sum_{i=0}^{k}(-1)^i\\binom{k}{i}[m-i]!_q$ whenever $k\\le m$ and $2k\\le m+1$."
],
"outside": [
"The general matrix-counting problem is separate. It is OPAC-011."
]
},
"opac-018": {
"theorem": "publication_root_polytope_projection_lt_two",
"file": "RootPolytopeProjections/PublicationTheorem.lean",
"label": "Theorem 1.1 of Li’s paper",
"setup": [
"Let $\\Phi$ be a finite reduced crystallographic root system and $P_\\Phi$ its root polytope, the convex hull of the roots. Let $U\\ne0$ be a subspace spanned by roots, and $\\pi_U$ the orthogonal projection onto $U$."
],
"maths": "There is one number $\\kappa$ with $1\\le\\kappa<2$ and $$\\pi_U(P_\\Phi)\\subseteq\\kappa\\,P_{\\Phi\\cap U}.$$",
"proved": [
"One scale factor below two covers the whole projected polytope.",
"The supporting bounds on single roots and on the fundamental weights."
],
"outside": [
"The exact best value of $\\kappa$ is a different question. It is OPAC-019."
],
"line": 41,
"code": "theorem EuclideanRootSystem.publication_root_polytope_projection_lt_two\n    (U : Submodule ℝ E) (hspan : Φ.IsRootSpanned U) [Nontrivial U] :\n    ∃ κ : ℝ, 1 ≤ κ ∧ κ < 2 ∧\n      U.orthogonalProjectionOnto '' Φ.rootPolytope ⊆\n        κ • (Φ.rootSubsystem U hspan).rootPolytope",
"also": []
},
"opac-019": {
"theorem": "kappa_isGreatest_index",
"file": "Kappa/Index.lean",
"label": "Theorem 1.2 of the paper",
"setup": [
"Let $\\Phi$ be a finite irreducible reduced crystallographic root system with simple roots $\\alpha_s$, and $\\alpha$ a long root. Let $f(\\Phi)$ be the determinant of the Cartan matrix and $f(\\Phi_s)$ the determinant without the row and column of $\\alpha_s$.",
"For a subspace $U\\ne0$ spanned by roots let $\\kappa(\\Phi,U)$ be the least $\\kappa\\ge1$ with $\\pi_U(P_\\Phi)\\subseteq\\kappa\\,P_{\\Phi\\cap U}$. The number $\\kappa(\\Phi)$ is the largest of them."
],
"maths": "$$\\kappa(\\Phi)=\\max\\Bigl(1,\\;\\max_s\\Bigl(2-\\frac{|\\alpha|^2}{|\\alpha_s|^2}\\cdot\\frac{f(\\Phi)}{f(\\Phi_s)}\\Bigr)\\Bigr).$$",
"proved": [
"For one subspace, $\\kappa(\\Phi,U)$ is the largest of $1$ and the numbers $2-2\\,\\mathrm{dist}(\\alpha,U)^2/|\\alpha|^2$ for the long roots $\\alpha$ outside $U$ (Theorem 1.1).",
"The same formula for the subspace spanned by all simple roots but one.",
"The least factor and the largest factor are attained."
],
"outside": [
"The table of values for the single types. It is calculated with exact fractions by check.py.",
"Reducible root systems."
],
"line": 155,
"code": "theorem kappa_isGreatest_index [Nonempty ι] [Φ.pairing.IsIrreducible] {i : ι}\n    (hi : Φ.IsLong i) :\n    IsGreatest ({1} ∪ Set.range fun s : b.support =>\n      2 - ‖Φ.pairing.root i‖ ^ 2 / ‖Φ.pairing.root s‖ ^ 2 *\n        ((Φ.indexOfConnection b : ℝ) / Φ.deletedIndexOfConnection b s)) Φ.kappa",
"also": []
},
"opac-021": {
"theorem": "opac021_localized_greene",
"file": "OPAC021.lean",
"label": "Lu’s Corollary 7.1",
"setup": [
"For a permutation $w$ of $1,\\ldots,n$, let $A_k$ be the largest total score of $k$ disjoint subsequences of $w$. A nonempty subsequence scores one more than its number of ascents.",
"Cut $w$ into $k$ consecutive pieces and add up the longest decreasing subsequence of each piece. Let $D_k$ be the largest total.",
"Put $\\lambda_k=A_k-A_{k-1}$ and $\\mu_k=D_k-D_{k-1}$."
],
"maths": "For every permutation $w$, $$\\lambda_1\\ge\\lambda_2\\ge\\cdots,\\quad \\mu_1\\ge\\mu_2\\ge\\cdots,\\quad \\sum_k\\lambda_k=\\sum_k\\mu_k=n,$$ and $\\mu$ is the conjugate of $\\lambda$: $$\\mu_k=\\#\\{\\,i:\\lambda_i\\ge k\\,\\}.$$",
"proved": [
"Both lists are partitions of n, and one is the conjugate of the other."
],
"outside": [
"OPAC-021 also asks for a direct proof. A computer cannot judge directness, so that part is assessed by reading the argument."
],
"line": 24,
"code": "theorem opac021_localized_greene {n : ℕ} (σ : Equiv.Perm (Fin n)) :\n    Antitone (GreeneKleitman.lamStar σ) ∧\n    Antitone (GreeneKleitman.muStar σ) ∧\n      (∑ i ∈ Finset.range n, GreeneKleitman.lamStar σ i = n) ∧\n      (∑ i ∈ Finset.range n, GreeneKleitman.muStar σ i = n) ∧\n      (∀ i ≥ n, GreeneKleitman.lamStar σ i = 0 ∧\n        GreeneKleitman.muStar σ i = 0) ∧\n      GreeneKleitman.IsConjugate (n := n)\n        (GreeneKleitman.lamStar σ) (GreeneKleitman.muStar σ)",
"also": []
},
"opac-022": {
"theorem": "lu_theorem_2_1_general",
"also": [
{
"name": "lu_theorem_2_1",
"file": "GreeneKleitman/Main.lean",
"line": 59
},
{
"name": "opac021",
"file": "GreeneKleitman/Main.lean",
"line": 84
}
],
"file": "GreeneKleitman/General.lean",
"label": "Lu’s Theorem 2.1",
"setup": [
"Take a finite partially ordered set $P$ with $n$ elements, a numbering $h$ of its elements by $1,\\ldots,n$, and a transitive relation $C$ that contains every pair $x<_Py$ with $h(x)<h(y)$ and only relates $x$ to $y$ when $h(x)<h(y)$.",
"Lu defines two running maxima $A_k$ and $D_k$ from this data. Put $\\lambda_k=A_k-A_{k-1}$ and $\\mu_k=D_k-D_{k-1}$."
],
"maths": "$$\\lambda_1\\ge\\lambda_2\\ge\\cdots,\\quad \\mu_1\\ge\\mu_2\\ge\\cdots,\\quad \\sum_k\\lambda_k=\\sum_k\\mu_k=n,$$ $$\\mu_k=\\#\\{\\,i:\\lambda_i\\ge k\\,\\}.$$",
"proved": [
"Both lists are partitions of n, and one is the conjugate of the other.",
"Applying the theorem to a permutation gives Lu’s Corollary 7.1, which is OPAC-021."
],
"line": 305,
"code": "theorem lu_theorem_2_1_general {α : Type*} [Fintype α]\n    (G : GeneralData α) :\n    Antitone G.lamGen ∧ Antitone G.muGen ∧\n      (∑ i ∈ Finset.range (Fintype.card α), G.lamGen i =\n        Fintype.card α) ∧\n      (∑ i ∈ Finset.range (Fintype.card α), G.muGen i =\n        Fintype.card α) ∧\n      (∀ i ≥ Fintype.card α, G.lamGen i = 0 ∧ G.muGen i = 0) ∧\n      (∀ q, G.muGen q =\n        ((Finset.range (Fintype.card α)).filter\n          fun i => q < G.lamGen i).card)"
},
"opac-034": {
"theorem": "banff_eq_banff'",
"file": "Banff/Main.lean",
"label": "Ervin–Jackson, Theorem 3.3",
"setup": [
"A quiver is a network of arrows. The class $\\mathcal B$ of Banff quivers is built up using cuts at covering pairs. The class $\\mathcal B^{\\prime}$ allows only the pairs that involve a source or a sink."
],
"maths": "For every quiver $Q$, $$Q\\in\\mathcal B\\iff Q\\in\\mathcal B^{\\prime}.$$",
"proved": [
"The two classes are the same, $\\mathcal B=\\mathcal B^{\\prime}$.",
"The same project proves Corollary 3.4: every nonempty Banff quiver is in class P. That is OPAC-035."
],
"line": 94,
"code": "theorem banff_eq_banff' {W : Type} {R : ClusterQuiver W} :\n    IsBanff W R ↔ IsBanff' W R",
"also": []
},
"opac-035": {
"theorem": "opac035_banff_subset_classP",
"file": "OPAC035.lean",
"label": "Ervin–Jackson, Corollary 3.4",
"setup": [
"A quiver is a network of arrows. $\\mathcal B$ is the class of Banff quivers. Class $\\mathcal P$ starts from the quiver with one vertex and grows by mutation and by triangular extensions."
],
"maths": "For every quiver $Q$ with at least one vertex and finitely many, $$Q\\in\\mathcal B\\ \\Longrightarrow\\ Q\\in\\mathcal P.$$",
"proved": [
"Every nonempty finite Banff quiver belongs to class P."
],
"outside": [
"The empty quiver is left out, and the theorem says so."
],
"line": 23,
"code": "theorem opac035_banff_subset_classP {W : Type} [Fintype W] [Nonempty W]\n    {R : Banff.ClusterQuiver W} (h : Banff.IsBanff W R) :\n    Banff.IsClassP W R",
"also": []
},
"opac-038": {
"theorem": "eventual_raw_and_miller",
"also": [
{
"name": "every_degree_limits",
"file": "Proof/AllDegrees.lean",
"line": 19
},
{
"name": "eventual_trace_limits",
"file": "Proof/AllTraceLimits.lean",
"line": 11
},
{
"name": "disproof",
"file": "Proof/QuantRateConclusion.lean",
"line": 69
}
],
"file": "Proof/AllCorollaries.lean",
"label": "Theorem A of the preprint",
"setup": [
"The character table of the symmetric group $S_n$ has a row $\\chi$ for each irreducible character and $p(n)$ columns, one for each conjugacy class. Let $N(\\chi)$ count the negative entries in the row $\\chi$. The sign row is $\\operatorname{sgn}$."
],
"maths": "For every sufficiently large $n$ there is a row $\\chi$ with $$N(\\chi)>N(\\operatorname{sgn}),\\qquad \\frac{N(\\chi)}{p(n)}\\ge\\frac{559}{1000},\\qquad \\frac{N(\\operatorname{sgn})}{p(n)}+\\frac{59}{1000}<\\frac{N(\\chi)}{p(n)}.$$ Along one family of rows the negative fraction tends to $$1-\\exp\\!\\Big(-\\frac{16\\pi}{25\\sqrt6}\\Big)\\approx0.5599.$$",
"proved": [
"Some row beats the sign row in every sufficiently large degree, so the answer to OPAC-038 is no.",
"In that family the number of parts divided by $n^{1/4}$ tends to $4/5$, and the fraction of zeros tends to $0$.",
"The same bounds hold when zero entries are left out of the count."
],
"outside": [
"Theorem A uses a fixed length constant of 4/5. The extension to every ratio, Proposition 2, is proved in the separate project Other-04.",
"The project does not find which row is the most negative. Other-03 shows that the largest share tends to 100%."
],
"line": 11,
"code": "theorem eventual_raw_and_miller :\n    ∀ᶠ n : ℕ in atTop,\n    ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V) (_ : Module.Finite ℂ V)\n      (ρ : Representation ℂ (Perm (Fin n)) V),\n    IsSimpleModule (MonoidAlgebra ℂ (Perm (Fin n))) ρ.asModule ∧\n    (∀ g, (LinearMap.trace ℂ V (ρ g)).im = 0) ∧\n    let N := Nat.card {C : ConjClasses (Perm (Fin n)) //\n      (LinearMap.trace ℂ V (ρ (Classical.choose (ConjClasses.mk_surjective C)))).re < 0}\n    let D := Nat.card {C : ConjClasses (Perm (Fin n)) //\n      LinearMap.trace ℂ V (ρ (Classical.choose (ConjClasses.mk_surjective C))) ≠ 0}\n    let S := Nat.card {C : ConjClasses (Perm (Fin n)) //\n      (Perm.sign (Classical.choose (ConjClasses.mk_surjective C)) : ℤ) < 0}\n    let P := Nat.card (ConjClasses (Perm (Fin n)))\n    0 < D ∧ S < N ∧ (559 : ℝ)/1000 ≤ (N : ℝ)/P ∧ (559 : ℝ)/1000 ≤ (N : ℝ)/D ∧\n      (S : ℝ)/P + 59/1000 < (N : ℝ)/P ∧ (S : ℝ)/P + 59/1000 < (N : ℝ)/D"
},
"stanley-05": {
"theorem": "disproof",
"also": [
{
"name": "small_counterexample",
"file": "Stanley05/Smaller.lean",
"line": 23
},
{
"name": "ball_counterexample",
"file": "Stanley05/Smaller.lean",
"line": 36
}
],
"file": "Stanley05/Main.lean",
"label": "Stanley’s question with k = 2",
"setup": [
"A simplicial complex is 2-fold acyclic if the complex and the link of every vertex have no homology. A rank-two interval $[F,G]$ holds the four faces between $F$ and $G$ when $G$ has two more vertices than $F$."
],
"maths": "There is a complex $\\Omega_3$ that is 2-fold acyclic over every commutative ring, but whose faces cannot be split into rank-two intervals: $$\\Omega_3\\ne\\bigsqcup_i\\,[F_i,G_i]\\quad\\text{with }|G_i|=|F_i|+2.$$",
"proved": [
"The conjecture fails for k = 2, over every commutative ring.",
"For $\\Omega_3$ no partition into rank-two intervals exists at all, even without the rule about the lower ends.",
"With that rule, which is part of Stanley’s question, a complex with 8 vertices and 84 faces fails too, and so does one with 9 vertices and 100 faces.",
"The one with 100 faces sits in $\\mathbb R^3$ with straight tetrahedra: any two faces meet exactly in the hull of their common vertices."
],
"outside": [
"The example $\\Omega_3$ is Doolittle and Goeckner’s. The two smaller ones are new and have not been peer reviewed.",
"The two smaller ones do have a partition if the lower ends may be arbitrary. Only $\\Omega_3$ has none at all.",
"That no complex with 7 or fewer vertices is a counterexample was found by a computer enumeration, not in Lean. Other values of k are not part of these files."
],
"line": 112,
"code": "theorem disproof (K : Type*) [CommRing K] : ¬ Problem5 K"
},
"stanley-06": {
"theorem": "stanley06",
"also": [
{
"name": "not_all_cohenMacaulay_partitionable",
"file": "Stanley06/Main.lean",
"line": 28
}
],
"file": "Stanley06/Main.lean",
"label": "Duval, Goeckner, Klivans and Martin, Theorem 3.5",
"setup": [
"A complex is partitionable if its faces split into intervals, one below each facet. A facet is a largest face."
],
"maths": "There is a simplicial complex $C_3$ on $16$ vertices that is pure and Cohen–Macaulay but not partitionable. So $$\\text{Cohen–Macaulay}\\ \\not\\Longrightarrow\\ \\text{partitionable}.$$",
"proved": [
"The complex C₃, with 42 tetrahedra, is Cohen–Macaulay.",
"It cannot be partitioned, so Stanley’s conjecture is false."
],
"line": 22,
"code": "theorem stanley06 :\n    ∃ Δ : Complex (Fin 16), Δ.Pure ∧ CohenMacaulay Δ ∧ ¬ Partitionable Δ"
},
"stanley-12": {
"hypothesis": true,
"label": "Nwabuisi’s theorem on row sums",
"setup": [
"Let $\\chi^\\lambda(\\mu)$ be the entry of the character table of the symmetric group $S_n$ in row $\\lambda$ and column $\\mu$. The row sum is $$R(\\lambda)=\\sum_{\\mu\\vdash n}\\chi^\\lambda(\\mu).$$",
"The paper describes a finite test. It takes $\\lambda$ and a whole number, and accepts or rejects it. Which of three tests is used depends on the shape of $\\lambda$."
],
"maths": "If Roichman’s bound on characters holds, then for every large enough $n$ and every $\\lambda\\vdash n$, $$R(\\lambda)=\\#\\{\\text{numbers that the test accepts for }\\lambda\\}.$$",
"proved": [
"For every large n, each row sum counts the numbers that pass the test. So no row sum is negative."
],
"assumed": [
"Roichman’s published bound on the size of characters is a hypothesis of the theorem. The paper states that nothing else is assumed beyond Lean’s standard axioms."
],
"outside": [
"That the test runs fast is part of the paper, not of this Lean statement.",
"The theorem gives no number n from which it holds.",
"The other proposed proof, by Pak and Slonim, is separate. Neither paper has been refereed."
]
},
"stanley-21": {
"theorem": "pca_epositive",
"file": "comparator/Challenge.lean",
"label": "Vailaya’s theorem on circular arc graphs",
"setup": [
"Place arcs on a circle so that no arc contains another. Join two arcs by an edge if they meet. The graph $G$ that arises is a proper circular arc graph. Unit interval graphs, the main case of the Stanley–Stembridge conjecture, are among them.",
"Let $X_G(x_1,\\ldots,x_N)$ add up one product $\\prod_v x_{\\text{colour of }v}$ for every way to colour the vertices with $N$ colours so that neighbours differ. Let $e_k$ be the sum of all products of $k$ different variables."
],
"maths": "For every such graph $G$ there is one polynomial $P$ whose coefficients are all zero or positive, with $$X_G(x_1,\\ldots,x_N)=P(e_1,e_2,\\ldots)\\qquad\\text{for every }N\\ge0.$$",
"proved": [
"Every proper circular arc graph is e-positive. This includes every unit interval graph.",
"The paper says that its change of basis and its formulas with tableaux are in Lean too."
],
"outside": [
"The step from unit interval graphs to all (3 + 1)-free posets is an earlier theorem of Guay-Paquet. The theorem shown here doesn’t include it.",
"The finer version with a variable $q$ is not covered.",
"This is a second proof. Hikita’s own proof is not in Lean here."
]
},
"stanley-11": {
"theorem": "schubert_product",
"file": "Schubert/Product.lean",
"label": "Lam’s inversion rule",
"setup": [
"The Schubert polynomials $\\mathfrak S_w$ multiply by the rule $\\mathfrak S_u\\mathfrak S_v=\\sum_w c^w_{uv}\\,\\mathfrak S_w$. The numbers $c^w_{uv}$ are the structure constants."
],
"maths": "$c^w_{uv}$ is the number of words that pass Lam’s inversion test for $(u,v,w)$.",
"proved": [
"The rule computes the coefficient of each Schubert polynomial in a product.",
"Both inputs are padded with fixed points, so that everything happens in one common rank."
],
"outside": [
"The library links to Lam’s archive and has no copy of the source."
]
},
"stanley-20": {
"theorem": "counterexample",
"also": [
{
"name": "disproof",
"file": "Stanley20.lean",
"line": 227
}
],
"file": "Stanley20.lean",
"label": "Stembridge’s ten-element example",
"setup": [
"For a labelled partially ordered set, list every ordering of the labels that respects the partial order. A descent is a place where the next label is smaller. Then $W(x)$ adds up $x^{\\text{descents}}$ over all the orderings."
],
"maths": "For Stembridge’s set of ten elements there are $113$ orderings and $$W(x)=x^2+14x^3+46x^4+41x^5+11x^6.$$ This polynomial does not have only real roots.",
"proved": [
"All 113 orderings are counted, which gives the polynomial.",
"A real-rooted polynomial would pass a sign test that this one fails.",
"So the Neggers–Stanley conjecture is false."
],
"outside": [
"Brändén found the first counterexamples. These files check one of Stembridge’s."
],
"line": 223,
"code": "theorem counterexample : ¬ RealRooted (W 10 covers)"
},
"stanley-22": {
"theorem": "stanley_22",
"also": [
{
"name": "first_failure",
"file": "Stable.lean",
"line": 157
},
{
"name": "second_failure",
"file": "Stable.lean",
"line": 163
},
{
"name": "disproof",
"file": "Stable.lean",
"line": 174
}
],
"file": "Stable.lean",
"label": "Two published examples",
"setup": [
"A graph is claw-free if no vertex has three neighbours with no edges between them. Its chromatic symmetric function $X_G$ records every proper colouring. It is Schur positive if each coefficient in $X_G=\\sum_\\lambda c_\\lambda s_\\lambda$ is zero or positive."
],
"maths": "There is a claw-free graph $G$ on $12$ vertices with $$c_{(3,3,3,3)}(G)=-64,$$ so $X_G$ is not Schur positive. A second graph on $12$ vertices has $c_{(3,3,3,3)}=-40$.",
"proved": [
"Lean goes through all 5,376 four-colour proper colourings of the first graph and all 7,680 of the second.",
"Neither graph is Schur positive, so the conjecture is false."
],
"outside": [
"The files check two examples. They do not check the claim that 12 vertices is the smallest possible size."
],
"line": 169,
"code": "theorem stanley_22 :\n    ∃ (vs : List Vertex) (A : Adj), vs.length = 12 ∧ vs.Nodup ∧\n    Simple A ∧ ClawFree A vs ∧ ¬ SchurPositive A vs"
},
"stanley-24": {
"theorem": "stanley24",
"also": [
{
"name": "stableOn_columnPoly_of_increasing",
"file": "Stanley24/Main.lean",
"line": 522
}
],
"file": "Stanley24/Main.lean",
"label": "The Haglund–Ono–Wagner conjecture",
"setup": [
"The permanent is like the determinant with every sign changed to plus. Let $A$ be a real $n\\times n$ matrix whose columns never decrease from top to bottom, and let $J$ be the matrix of all ones."
],
"maths": "$$\\operatorname{per}(xJ+A)=n!\\,\\prod_{i=1}^{n}(x-r_i)\\qquad\\text{with every }r_i\\text{ real}.$$",
"proved": [
"All the roots are real, for every size n.",
"The stronger result of Brändén, Haglund, Visontai and Wagner, in several variables, is included."
],
"line": 580,
"code": "theorem stanley24 {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)\n    (hA : ∀ j i k, i ≤ k → A i j ≤ A k j) :\n    diagonalPermanent A ≠ 0 ∧ (diagonalPermanent A).Splits ∧\n      (diagonalPermanent A).coeff n = n.factorial"
},
"other-01": {
"theorem": "diam_flipGraph",
"also": [
{
"name": "diam_flipGraph_eq_Dmn",
"file": "Other01/Main.lean",
"line": 64
},
{
"name": "slowest_chain",
"file": "Other01/SlowestChain.lean",
"line": 65
}
],
"file": "Other01/Main.lean",
"label": "Theorem 1.2 of the paper",
"setup": [
"Each fold pattern of the $m\\times n$ Miura-ori matches a grid of heights. A flip changes one height at a peak or a dip. The diameter is the largest number of flips ever needed to turn one pattern into another.",
"Write $r=\\min(m,n)$ and $s=\\max(m,n)$. Put $\\varepsilon=1$ if $m+n$ is odd and $\\varepsilon=0$ if it is even."
],
"maths": "For all $m,n\\ge2$, $$\\operatorname{diam}=\\frac{r}{12}\\left(3s^2+r^2-4+3\\varepsilon\\right).$$",
"proved": [
"The exact diameter for every rectangle.",
"Any pattern can be reached from any other.",
"Gupta’s slowest-chain conjecture."
],
"outside": [
"The proof starts from the height-function graph. The match with real crease patterns is outside the formalisation."
],
"line": 76,
"code": "theorem diam_flipGraph (hm : 2 ≤ m) (hn : 2 ≤ n) :\n    ((flipGraph m n).diam : ℚ) =\n      ((min m n : ℕ) : ℚ) / 12 *\n        (3 * ((max m n : ℕ) : ℚ) ^ 2 + ((min m n : ℕ) : ℚ) ^ 2 - 4 +\n          3 * (if Odd (m + n) then 1 else 0))"
},
"other-02": {
"theorem": "degree_eight",
"also": [
{
"name": "aggregate_eight",
"file": "Other02/Final.lean",
"line": 165
},
{
"name": "E8_formula",
"file": "Other02/Final.lean",
"line": 52
},
{
"name": "guptaInputs",
"file": "Other02/Final.lean",
"line": 88
},
{
"name": "transferTables",
"file": "Other02/Final.lean",
"line": 104
}
],
"file": "Other02/Final.lean",
"label": "Theorem 1.1 of the paper",
"setup": [
"Each fold pattern of the $m\\times n$ Miura-ori matches a grid of heights. Each peak and each dip gives one possible flip.",
"For a split $a+b=8$ with $1\\le a\\le b$, count the grids with $a$ dips and $b$ peaks. Let $R_{(a,b)}(m,n)$ be the part of the count left over after the single-side terms are taken away."
],
"maths": "There is a polynomial $P$ of total degree at most $5$ with $$R_{(a,b)}(m,n)=P(m,n)\\qquad\\text{for all }m,n\\ge7,$$ and along each thin strip with $2\\le m\\le6$ or $2\\le n\\le6$ it is a polynomial of degree at most $5$ in the other side.",
"proved": [
"The bound for every split of eight.",
"The exact formula for the number of patterns with 8 flips, for all $m,n\\ge7$.",
"The results that the paper quotes from Gupta, for eight flips, and Theorem 3.1 of the paper.",
"Every number in Tables 1 and 2, counted by a program that is proved correct and run by Lean’s kernel."
],
"outside": [
"The proof starts from the height functions. The match with real crease patterns is outside the formalisation."
],
"line": 155,
"code": "theorem degree_eight (a b : ℕ) (hab : a + b = 8) (ha : 1 ≤ a) (hle : a ≤ b) :\n    (∃ P : MvPolynomial (Fin 2) ℚ, P.totalDegree ≤ 5 ∧\n      ∀ m n : ℕ, 7 ≤ m → 7 ≤ n → (R a b m n : ℚ) = MvPolynomial.eval ![(m : ℚ), n] P) ∧\n    (∀ m, 2 ≤ m → m ≤ 6 → ∃ p : Polynomial ℚ, p.natDegree ≤ 5 ∧\n      ∀ n : ℕ, 7 ≤ n → (R a b m n : ℚ) = p.eval (n : ℚ)) ∧\n    (∀ n, 2 ≤ n → n ≤ 6 → ∃ p : Polynomial ℚ, p.natDegree ≤ 5 ∧\n      ∀ m : ℕ, 7 ≤ m → (R a b m n : ℚ) = p.eval (m : ℚ))"
},
"other-03": {
"theorem": "trace_limit",
"also": [
{
"name": "trace_supremum",
"file": "Hopkins/ContourPattern.lean",
"line": 568
},
{
"name": "maximum_limit",
"file": "ZTrace.lean",
"line": 80
},
{
"name": "pattern_estimate",
"file": "Hopkins/ContourPattern.lean",
"line": 502
}
],
"file": "Hopkins/ContourPattern.lean",
"label": "The limit of the largest share",
"setup": [
"Let $V$ run through the irreducible complex representations of the symmetric group $S_n$. Count the conjugacy classes on which the trace of $V$ is negative, and divide by the number of all classes. Let $M_-(n)$ be the largest such share, and $M_0(n)$ the largest share of classes with trace zero."
],
"maths": "$$\\lim_{n\\to\\infty}M_-(n)=1\\qquad\\text{and}\\qquad\\lim_{n\\to\\infty}M_0(n)=1.$$ The value $1$ is the least upper bound of the shares $M_-(n)$ with $n\\ge1$, and it is never reached.",
"proved": [
"Some row of the character table is negative on more than any fixed share below 100% of the classes, for every large n.",
"Some row is zero on more than any fixed share below 100% of the classes, for every large n.",
"No row is negative everywhere, because every trace is positive at the identity.",
"The estimate for the long parts of the rows, with a separate bound for each set of misplaced variables."
],
"outside": [
"The proof gives no number n from which a share such as 60% is reached.",
"It does not say which row is the most negative one for a given n."
],
"line": 560,
"code": "theorem trace_limit : Tendsto traceMaximum atTop (nhds 1)\n\ntheorem trace_supremum :\n    IsLUB degreeMaxima 1 ∧ sSup degreeMaxima = 1 ∧ 1 ∉ degreeMaxima"
},
"other-04": {
"theorem": "comparison_every_ratio",
"also": [
{
"name": "negative_limit",
"file": "Contour/Consequences.lean",
"line": 18
},
{
"name": "zero_limit",
"file": "Contour/Consequences.lean",
"line": 24
},
{
"name": "maximum_bound",
"file": "Contour/Consequences.lean",
"line": 30
},
{
"name": "proposition_two",
"file": "Contour/AllRatios.lean",
"line": 420
}
],
"file": "Contour/Consequences.lean",
"label": "Proposition 2 of the OPAC-038 preprint",
"setup": [
"Let $N(\\chi)$ count the negative entries in the row $\\chi$ of the character table of $S_n$, which has $p(n)$ columns. Section 2 of the preprint builds a row $\\lambda_n$ for each $0<\\gamma<1$ and each large $n$.",
"To each column belong two whole numbers $A$ and $B$, the constant terms. The number $r$ counts the parts of $\\lambda_n$ without the last one."
],
"maths": "For every fixed $0<\\gamma<1$, outside a vanishing share of the columns, there is $X>0$ with $$|A-X|\\le\\varepsilon_nX,\\qquad|B-r^2A|\\le\\varepsilon_n\\sqrt n\\,X,\\qquad\\varepsilon_n\\to0.$$ Hence $$\\frac{N(\\lambda_n)}{p(n)}\\longrightarrow1-e^{-\\gamma},\\qquad\\liminf_{n\\to\\infty}\\ \\max_\\chi\\frac{N(\\chi)}{p(n)}\\ \\ge\\ 1-\\frac1e.$$",
"proved": [
"The comparison holds for the exact rows of Section 2, with their rounding rules.",
"The fraction of negative entries in $\\lambda_n$ tends to $1-e^{-\\gamma}$, and the fraction of zeros tends to $0$.",
"Rows that are as close as you like to being 1 − 1/e, about 63.2%, negative exist for every large n."
],
"outside": [
"The proof gives no number n from which the rows beat the sign row.",
"The columns that are left out are those of Lemma 3 of the preprint and two more sets, whose shares also tend to 0."
],
"line": 13,
"code": "theorem comparison_every_ratio {γ : ℝ} (hg : 0 < γ) (hu : γ < 1) {e : ℕ → List ℕ}\n    (spec : SectionTwo γ e) : UniformComparison e\n\ntheorem negative_limit {γ : ℝ} (hg : 0 < γ) (hu : γ < 1) {e : ℕ → List ℕ}\n    (spec : SectionTwo γ e) :\n    Tendsto (fun n => rawShare n (e n)) atTop (𝓝 (1-exp (-γ)))\n\ntheorem maximum_bound :\n    1-exp (-1) ≤ liminf rawMax atTop ∧ 1-exp (-1) ≤ liminf nonzeroMax atTop"
},
"other-20": {
"theorem": "every_row_share",
"also": [
{
"name": "every_alternating_share",
"file": "SignLaws/Full.lean",
"line": 368
},
{
"name": "every_wreath_share",
"file": "SignLaws/EvenSigned.lean",
"line": 402
},
{
"name": "every_even_signed_share",
"file": "SignLaws/EvenSigned.lean",
"line": 422
},
{
"name": "some_zeros",
"file": "SignLaws/HookZeros.lean",
"line": 313
},
{
"name": "inside",
"file": "SignLaws/Interior.lean",
"line": 468
},
{
"name": "odd_column",
"file": "SignLaws/Balance.lean",
"line": 82
},
{
"name": "alternating_negative",
"file": "SignLaws/Alternating.lean",
"line": 64
},
{
"name": "alternating_vanishing",
"file": "SignLaws/Alternating.lean",
"line": 107
},
{
"name": "edge",
"file": "SignLaws/Edge.lean",
"line": 20
},
{
"name": "alternating_edge",
"file": "SignLaws/AltEdge.lean",
"line": 356
}
],
"file": "SignLaws/Full.lean",
"label": "Theorems 1.1 to 1.4, 1.6, 1.8 and 3.1 and Corollary 1.5 of the paper",
"setup": [
"Let $V$ run through the irreducible complex representations of the symmetric group $S_n$. Count the conjugacy classes on which the trace of $V$ is negative, and those on which it is zero, and divide by the number of all classes."
],
"maths": "Let $0\\le a\\le1$ and $\\varepsilon>0$. For every large $n$ some $V$ has real traces, a share of negative traces with $$|\\,\\text{share}-a\\,|<\\varepsilon,$$ and a share of zeros below $\\varepsilon$. The same $V$ has these properties among all classes, among the even classes and among the odd classes.",
"proved": [
"Rows with every share of negative entries from 0 to 1 and almost no zeros, for every large n.",
"The same shares if only the even classes or only the odd classes are counted.",
"Every odd column has as many positive as negative entries.",
"For the alternating groups the same shares, a row that is almost entirely negative and a row that is almost entirely zero, for every large n.",
"Rows with some zeros: for every large N some row with n between N and 2N has a share of zeros between any two bounds that are more than one half apart, for example between 24% and 75%.",
"A limit inside the triangle: for infinitely many n some row has at least 25% zeros, and its shares of positive and of negative entries both stay above one fixed number.",
"Columns with one long cycle of odd length: the limits of the shares of positive and negative entries, with almost no zeros. They give every share of negative entries from 0 to one half.",
"Columns with one long cycle of even length: the limit of the share of zeros, which can be every number from 0 to 1. The two signs are balanced.",
"Columns with a fixed list of cycles and many fixed points: the limits of the shares of positive and negative entries, with almost no zeros. If all these cycles are odd, almost every entry is positive.",
"The free cumulants of the limit shape: zero for odd index, positive for even index, with their generating function.",
"Wreath products and the Weyl groups of types B and D: again every share of negative entries from 0 to 1 with almost no zeros, and a row that is almost entirely zero, for every large n.",
"The general formula for the size and the sign of the entries in the rows that are used here, for any number of clusters and any number of colours. Almost all columns satisfy its conditions."
],
"outside": [
"The problem is open. The proved theorems are only partial answers.",
"The proof gives no number n from which a given share is reached.",
"It does not say where the limit inside the triangle lies."
],
"line": 353,
"code": "theorem every_row_share (a : ℝ) (h0 : 0 ≤ a) (h1 : a ≤ 1) (ε : ℝ) (hε : 0 < ε) :\n    ∀ᶠ n : ℕ in atTop, ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V)\n        (_ : Module.Finite ℂ V) (ρ : Representation ℂ (Perm (Fin n)) V),\n      IsSimpleModule (MonoidAlgebra ℂ (Perm (Fin n))) ρ.asModule ∧\n      (∀ g, (LinearMap.trace ℂ V (ρ g)).im = 0) ∧\n      ∀ S : ConjClasses (Perm (Fin n)) → Prop,\n        S = (fun _ => True) ∨ S = (fun C => ∀ g, ConjClasses.mk g = C → sign g = 1) ∨\n          S = (fun C => ∀ g, ConjClasses.mk g = C → sign g = -1) →\n        |(Nat.card {C // S C ∧ ∀ g, ConjClasses.mk g = C →\n            (LinearMap.trace ℂ V (ρ g)).re < 0} : ℝ)/Nat.card {C // S C} - a| < ε ∧\n        (Nat.card {C // S C ∧ ∀ g, ConjClasses.mk g = C →\n            LinearMap.trace ℂ V (ρ g) = 0} : ℝ)/Nat.card {C // S C} < ε"
},
"other-05": {
"hypothesis": true,
"theorem": "conjecture",
"file": "native/NativeTheorem.lean",
"label": "The balanced-pair conclusion",
"setup": [
"Take a finite partially ordered set that is not already a single chain, and look at every ordering that respects it. Let $p(x,y)$ be the fraction of these orderings with $x$ before $y$."
],
"maths": "If the Kahn–Saks inequality holds, there are two elements $x\\ne y$ with $$\\frac13\\le p(x,y)\\le\\frac23.$$",
"proved": [
"The balanced pair exists, given the inequality below.",
"Outside one described family of orders, both fractions are above 0.3337."
],
"assumed": [
"<code>LogConcavity</code>: Kahn and Saks’s theorem on rank differences is a hypothesis.",
"The finite certificate uses <code>native_decide</code>, so it trusts Lean’s compiler as well as its kernel."
],
"outside": [
"This is a separate development from Aguilera’s proof.",
"The library links to the project and has no copy of the source."
]
},
"other-06": {
"theorem": "dittert_conjecture",
"file": "Dittert/Proof.lean",
"label": "The Dittert conjecture, every size",
"setup": [
"Let $A$ be an $n\\times n$ matrix of nonnegative real numbers that add up to $n$. Put $$\\varphi(A)=\\prod_i(\\text{sum of row }i)+\\prod_j(\\text{sum of column }j)-\\operatorname{per}(A).$$ Let $J_n$ be the matrix of all ones."
],
"maths": "For every $n\\ge1$, $$\\varphi(A)\\le\\varphi\\!\\left(\\tfrac1nJ_n\\right),$$ with equality only when $A=\\tfrac1nJ_n$.",
"proved": [
"The inequality in every dimension.",
"The equality case."
],
"outside": [
"This is independent of the proof by Dai and co-authors."
],
"line": 9128,
"code": "theorem dittert_conjecture (n : ℕ) (hn : 0 < n) (A : Matrix (Fin n) (Fin n) ℝ)\n    (hA : A ∈ K n) :\n    φ A ≤ φ ((1 / n : ℝ) • J n) ∧\n      (φ A = φ ((1 / n : ℝ) • J n) → A = (1 / n : ℝ) • J n)",
"also": []
},
"other-07": {
"theorem": "z_even",
"also": [
{
"name": "z_odd_values",
"file": "FormalConjectures/Paper/LatinSquare.lean",
"line": 117
}
],
"file": "FormalConjectures/Paper/LatinSquare.lean",
"label": "The even cyclic case",
"setup": [
"The addition table of the whole numbers modulo $n$ is a Latin square. A transversal picks one cell from each row and column, with every symbol used once. Let $z(n)$ be the number of transversals of that table."
],
"maths": "$$z(n)=0\\qquad\\text{for every even }n\\ge2.$$",
"proved": [
"The addition table modulo an even number has no transversal.",
"Small counts: $z(1)=1$, $z(3)=3$, $z(5)=15$ and $z(7)=133$."
],
"assumed": [
"The small counts use <code>native_decide</code>, so they trust Lean’s compiler as well as its kernel."
],
"outside": [
"The two general conjectures, on squares of odd order and on near-transversals, are written down with <code>sorry</code> in place of a proof."
],
"line": 121,
"code": "theorem z_even (n : ℕ) : z (2 * (n + 1)) = 0"
},
"other-08": {
"theorem": "lower",
"also": [
{
"name": "reuse_from_geometry",
"file": "lrc20/Uniform.lean",
"line": 386
}
],
"file": "lrc20/Uniform.lean",
"label": "Up to ten runners",
"setup": [
"One runner stands still and $k$ others run around a circular track of length $1$ at different whole-number speeds $v_1,\\ldots,v_k>0$. Write $\\lVert u\\rVert$ for the distance from $u$ to the nearest whole number."
],
"maths": "If $k\\le9$, there is a time $t$ with $$\\lVert t\\,v_i\\rVert\\ge\\frac1{k+1}\\qquad\\text{for every }i.$$",
"proved": [
"Every group of up to ten runners, counting the one standing still."
],
"outside": [
"Larger groups, up to $k=19$, also rely on external computations. The Lean theorem takes their results as hypotheses.",
"Any number of runners is still an open question."
],
"line": 90,
"code": "theorem lower (k : ℕ) (h : k ≤ 9) : LRC k"
},
"other-09": {
"theorem": "lower_six_kernel",
"file": "AlmanacSolution.lean",
"label": "Six symbols",
"setup": [
"A superpermutation on $n$ symbols is a word that contains every ordering of the $n$ symbols as a block. Let $S(n)$ be the shortest possible length."
],
"maths": "$$S(6)\\ge872.$$",
"proved": [
"Every superpermutation on six symbols has length at least 872. This matches Houston’s example, so 872 is the exact answer."
],
"outside": [
"Houston’s example gives the other half and is not part of this theorem.",
"Seven symbols remain open.",
"The library links to the project and has no copy of the source."
]
},
"other-10": {
"theorem": "upper_seven",
"also": [
{
"name": "upper_four",
"file": "formal/LeapsInBounds/Proofs/StampFoldingCount.lean",
"line": 143
},
{
"name": "upper_five",
"file": "formal/LeapsInBounds/Proofs/StampFoldingCount.lean",
"line": 145
},
{
"name": "upper_six",
"file": "formal/LeapsInBounds/Proofs/StampFoldingCount.lean",
"line": 147
}
],
"file": "formal/LeapsInBounds/Proofs/StampFoldingCount.lean",
"label": "Strips of four to seven stamps",
"setup": [
"Let $T(n)$ be the number of ways to fold a strip of $n$ stamps into one flat stack."
],
"maths": "$$T(4)\\le16,\\qquad T(5)\\le50,\\qquad T(6)\\le144,\\qquad T(7)\\le462.$$",
"proved": [
"These four upper bounds, using noncrossing permutations. Lean’s kernel does the counting."
],
"outside": [
"Matching lower bounds are not in this file.",
"A general formula, and the growth rate for long strips, remain open."
],
"line": 149,
"code": "theorem upper_four : StampUpperBound 4 16\n\ntheorem upper_five : StampUpperBound 5 50\n\ntheorem upper_six : StampUpperBound 6 144\n\ntheorem upper_seven : StampUpperBound 7 462"
},
"other-11": {
"theorem": "allowedSetSize_le",
"file": "FormalConjectures/GreensOpenProblems/72.lean",
"label": "The column bound",
"setup": [
"Choose points of an $N\\times N$ grid so that no $k$ of them lie on one straight line. Let $M_k(N)$ be the largest number of points possible."
],
"maths": "$$M_k(N)\\le(k-1)N,\\qquad\\text{so}\\qquad M_3(N)\\le2N.$$",
"proved": [
"The upper bound for every k and every grid size."
],
"outside": [
"Whether every grid reaches 2N is open. That statement, and several known results in the same file, have <code>sorry</code> in place of a proof."
],
"line": 61,
"code": "theorem allowedSetSize_le {k : ℕ} {N : ℕ} :\n    AllowedSetSize k N ≤ (k - 1) * N",
"also": []
},
"other-12": {
"theorem": "uniformIntegerRudin",
"file": "lean/integration/Unconditional.lean",
"label": "The square-root bound",
"setup": [
"Let $Q(N)$ be the largest number of perfect squares among $N$ equally spaced whole numbers $a,\\,a+q,\\,\\ldots,\\,a+(N-1)q$ with $q\\ne0$."
],
"maths": "There is a constant $C$ with $$Q(N)\\le C\\sqrt N$$ for every $N\\ge1$.",
"proved": [
"The bound for every progression, with one constant for all of them.",
"It joins Kravatskiy’s reduction to a formal proof of the abc theorem."
],
"outside": [
"It does not say which progression has the most squares.",
"The library links to the project and has no copy of the source."
]
},
"other-13": {
"theorem": "erdosRadoSunflower",
"file": "lean/OAI/Combinatorics/Sunflower/FixedBase.lean",
"label": "Sets of equal size",
"setup": [
"Sets $A_1,\\ldots,A_r$ form a sunflower with $r$ petals if every two of them share exactly the same elements."
],
"maths": "For each $r\\ge3$ there is a whole number $C\\ge1$ such that, for every $k$, any family of more than $C^{\\,k}$ sets with $k$ elements each contains a sunflower with $r$ petals.",
"proved": [
"An exponential bound whose base depends only on the number of petals."
],
"outside": [
"The paper also estimates how the base depends on the petal count. The Lean statement does not."
],
"line": 41,
"code": "theorem erdosRadoSunflower (r : ℕ) (hr : 3 ≤ r) :\n    ∃ C : ℕ, 1 ≤ C ∧ ∀ (k : ℕ) (α : Type u) (F : Finset (Finset α)),\n      (∀ A ∈ F, A.card = k) → C ^ k < F.card →\n      ∃ G ⊆ F, G.card = r ∧ ∃ K : Finset α,\n        ∀ A ∈ G, ∀ B ∈ G, A ≠ B → A ∩ B = K",
"also": []
},
"other-14": {
"theorem": "frankl_union_closed_4002",
"also": [
{
"name": "frankl_union_closed_nat_4002",
"file": "Solution.lean",
"line": 33
},
{
"name": "frankl_inclusion_monotone_4002",
"file": "Solution.lean",
"line": 42
}
],
"file": "Solution.lean",
"label": "The 40.02% bound",
"setup": [
"A finite family $\\mathcal F$ of sets is union-closed if $A\\cup B$ is in $\\mathcal F$ whenever $A$ and $B$ are. Suppose at least one member is not empty."
],
"maths": "Some element $x$ satisfies $$\\frac{\\#\\{S\\in\\mathcal F:x\\in S\\}}{\\#\\mathcal F}>\\frac{2001}{5000}=0.4002.$$",
"proved": [
"Some element lies in more than 40.02% of the sets.",
"A weighted version of the same bound."
],
"outside": [
"The conjecture asks for at least 50%, which is still open.",
"The <code>sorry</code> marks are in Challenge.lean, which lists the statements to be proved. Solution.lean proves them."
],
"line": 25,
"code": "theorem frankl_union_closed_4002 {α : Type*} [DecidableEq α]\n    (F : Finset (Finset α)) (huc : IsUnionClosed F) (hne : HasNonemptySet F) :\n    ∃ x : α, (2001 / 5000 : ℝ) < elementFreq F x"
},
"other-15": {
"theorem": "propertyBNumber_two",
"also": [
{
"name": "propertyBNumber_one",
"file": "FormalConjectures/Wikipedia/PropertyB.lean",
"line": 67
}
],
"file": "FormalConjectures/Wikipedia/PropertyB.lean",
"label": "The first two values",
"setup": [
"Let $m(n)$ be the smallest size of a collection of $n$-element sets such that every colouring of the points with two colours leaves some set all one colour."
],
"maths": "$$m(1)=1,\\qquad m(2)=3.$$",
"proved": [
"These two values."
],
"outside": [
"The values for n = 3 and n = 4, the bounds for n = 5 and the growth conjecture are written down with <code>sorry</code> in place of a proof."
],
"line": 108,
"code": "theorem propertyBNumber_one : propertyBNumber 1 = 1\n\ntheorem propertyBNumber_two : propertyBNumber 2 = 3"
},
"other-16": {
"theorem": "M_eq_M'",
"also": [
{
"name": "equivMonotoneSperner",
"file": "FormalConjectures/Wikipedia/DedekindNumber.lean",
"line": 219
}
],
"file": "FormalConjectures/Wikipedia/DedekindNumber.lean",
"label": "Two ways to count",
"setup": [
"Let $M(n)$ count the monotone yes-or-no functions of $n$ yes-or-no inputs. Let $M^{\\prime}(n)$ count the families of subsets of $\\{1,\\ldots,n\\}$ in which no set contains another."
],
"maths": "$$M(n)=M^{\\prime}(n)\\qquad\\text{for every }n.$$",
"proved": [
"The two descriptions always give the same count, by an explicit matching.",
"Small values: $M(0)=2$, $M(1)=3$, $M(2)=6$ and $M(3)=20$."
],
"assumed": [
"The small values use <code>native_decide</code>, so they trust Lean’s compiler as well as its kernel."
],
"outside": [
"It does not compute $M(10)$. Kisielewicz’s formula is written down with <code>sorry</code> in place of a proof."
],
"line": 228,
"code": "theorem M_eq_M' : M  = M'"
},
"other-17": {
"theorem": "ramsey_3_3",
"also": [
{
"name": "ramseyProp_3_3_6",
"file": "SmallRamsey/Ramsey.lean",
"line": 82
},
{
"name": "not_ramseyProp_3_3_5",
"file": "SmallRamsey/Ramsey.lean",
"line": 113
}
],
"file": "SmallRamsey/Ramsey.lean",
"label": "Six people at a party",
"setup": [
"$R(s,t)$ is the smallest number of people that always includes $s$ who all know each other or $t$ who are all strangers."
],
"maths": "$$R(3,3)=6.$$",
"proved": [
"Six people are always enough.",
"Five people are not: five in a ring give a counterexample."
],
"outside": [
"The larger Ramsey numbers are not covered. The bound R(5,5) ≤ 46 comes from a paper."
],
"line": 125,
"code": "theorem ramsey_3_3 : ramsey 3 3 = 6"
},
"other-18": {
"theorem": "uniform_lower_bound",
"also": [
{
"name": "exists_uniform_lower_bound",
"file": "lean/OAI/Combinatorics/ProgressionColoring/Main.lean",
"line": 29
},
{
"name": "kthRoot_tendsto",
"file": "lean/OAI/Combinatorics/ProgressionColoring/Main.lean",
"line": 35
}
],
"file": "lean/OAI/Combinatorics/ProgressionColoring/Main.lean",
"label": "A lower bound for long progressions",
"setup": [
"$W(r,k)$ is the smallest $N$ such that every colouring of $1,\\ldots,N$ with $r$ colours has $k$ equally spaced numbers of one colour."
],
"maths": "There is a $K$ such that, for all $k\\ge K$ and all $r\\ge2$, $$W(r,k)>k^{\\,k\\lfloor\\log_2 r\\rfloor/100000}.$$",
"proved": [
"The bound for all sufficiently long progressions and any number of colours.",
"So $W(r,k)^{1/k}$ grows without limit for each fixed $r\\ge2$."
],
"outside": [
"This is separate from the six-term calculation in the article.",
"It gives no exact value."
],
"line": 12,
"code": "theorem uniform_lower_bound :\n    ∃ K : ℕ, ∀ k ≥ K, ∀ r ≥ 2,\n      (k : ℝ) ^ ((1 / 100000 : ℝ) * k * (Nat.log 2 r : ℝ)) < (W r k : ℝ)"
},
"other-19": {
"theorem": "connective_constant_le_unconditional",
"also": [
{
"name": "bridge_bound",
"file": "lean/Saw38a/Final.lean",
"line": 47
}
],
"file": "lean/Saw38a/Final.lean",
"label": "An upper bound for the growth constant",
"setup": [
"Let $c_n$ count the walks of $n$ steps on the square grid that never visit a point twice. The growth constant is $\\mu=\\lim_{n\\to\\infty}c_n^{1/n}$."
],
"maths": "The limit $\\mu$ exists and $$\\mu\\le\\frac{105432502045487}{39656386815908}<2.6586513.$$",
"proved": [
"The limit exists.",
"The upper bound."
],
"assumed": [
"The project’s axiom report includes 181 native computation checks, so it trusts Lean’s compiler as well as its kernel."
],
"outside": [
"The exact value of the constant is still unknown.",
"Jensen’s paper counts walks of fixed lengths, which is a different result."
],
"line": 60,
"code": "theorem connective_constant_le_unconditional :\n    ∃ μ : ℝ, Tendsto (fun n : ℕ => (sawCount n : ℝ) ^ ((1 : ℝ) / n)) atTop (𝓝 μ) ∧\n      μ ≤ (105432502045487 : ℝ) / 39656386815908 ∧ μ < 2.6586513"
}
};
