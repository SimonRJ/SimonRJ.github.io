// Plain-words guide for the Lean viewer: a glossary of Lean words and
// symbols, and a short tour of the main theorem of each project.
// The Lean code itself is never stored here: the viewer quotes the files.
(function () {
  'use strict';

  // ---------- Glossary ----------
  // kind: tactic (a proof step), word (part of Lean's language), symbol, axiom.
  var G = {};
  function add(kind, words, text) { words.split(' ').forEach(function (w) { G[w] = { kind: kind, text: text, word: w }; }); }

  // Proof steps (tactics)
  add('tactic', 'intro intros rintro', 'Takes the next “for every …” or “if …” from the goal and gives it a name, like saying “let x be any number” or “suppose h is true”.');
  add('tactic', 'exact', 'Finishes the goal by handing Lean something that is exactly what the goal asks for.');
  add('tactic', 'apply', 'Uses a known result whose conclusion matches the goal. What is left to show is that result’s assumptions.');
  add('tactic', 'refine', 'Like <code>exact</code>, but leaves holes marked <code>?_</code> to be filled in by the next steps.');
  add('tactic', 'rw rewrite nth_rewrite rwa', 'Rewrites: uses an equation <code>a = b</code> to replace <code>a</code> by <code>b</code> in the goal, like substituting in algebra.');
  add('tactic', 'simp simp_all dsimp', 'Simplifies: Lean tries a big list of known tidy-up facts (like <code>x + 0 = x</code>) over and over.');
  add('tactic', 'simpa', 'Simplifies both the goal and a fact, then checks they match.');
  add('tactic', 'omega', 'Solves puzzles about whole numbers with +, −, ≤ and constants automatically, like an expert at linear arithmetic.');
  add('tactic', 'linarith nlinarith', 'Proves an inequality by adding up the inequalities it already knows, with the right multiples.');
  add('tactic', 'positivity', 'Proves that something is positive or at least zero, by looking at how it is built.');
  add('tactic', 'ring ring_nf', 'Proves two algebra expressions are equal by expanding and collecting terms, the way you would by hand.');
  add('tactic', 'field_simp', 'Clears fractions so that <code>ring</code> or <code>linarith</code> can finish.');
  add('tactic', 'linear_combination', 'Proves an equation by adding known equations with chosen multiples.');
  add('tactic', 'norm_num', 'Does exact arithmetic with actual numbers, like checking <code>2 + 2 = 4</code> or <code>7 &lt; 10</code>.');
  add('tactic', 'decide', 'Asks Lean to check a finite statement by working it all out. <code>decide +kernel</code> makes Lean’s small trusted core do the whole calculation itself.');
  add('tactic', 'native_decide', 'Checks by running compiled code. The result also depends on the compiler and execution environment.');
  add('tactic', 'constructor', 'Splits a goal like “A and B” (or “A if and only if B”) into separate goals.');
  add('tactic', 'cases rcases obtain', 'Opens up a fact to use its pieces, for example turning “there is an x with P x” into an actual x and a proof of P x.');
  add('tactic', 'induction', 'Proof by induction: prove the first case, then show each case follows from the one before.');
  add('tactic', 'have', 'Proves a smaller fact on the way and gives it a name to use later.');
  add('tactic', 'show change', 'Restates the goal in an equivalent form that is easier to read or use.');
  add('tactic', 'calc', 'A chain of steps <code>a = b = c ≤ d</code>, each with its own reason, like a worked calculation.');
  add('tactic', 'unfold delta', 'Replaces a defined word by its definition.');
  add('tactic', 'by_contra by_contradiction exfalso absurd contradiction', 'Proof by contradiction: assume the opposite and show it leads to something impossible.');
  add('tactic', 'by_cases split_ifs', 'Splits into cases, for example “when the condition holds” and “when it does not”.');
  add('tactic', 'use exists', 'Proves “there exists …” by naming the thing that works.');
  add('tactic', 'rfl', 'Both sides are the same once everything is worked out, so they are equal.');
  add('tactic', 'exact_mod_cast push_cast norm_cast', 'Deals with moving between number systems, such as a whole number viewed as a real number.');
  add('tactic', 'ext funext', 'Two things are equal if they agree at every point: this step reduces the goal to checking each point.');
  add('tactic', 'congr gcongr', 'Reduces a goal about two similar-looking expressions to goals about their differing parts.');
  add('tactic', 'interval_cases fin_cases', 'Checks every value in a small range one by one.');
  add('tactic', 'subst', 'Replaces a variable everywhere by the value it is known to equal.');
  add('tactic', 'trivial tauto aesop', 'Lets Lean search for a short proof by itself.');
  add('tactic', 'left right', 'To prove “A or B”, choose which side to prove.');
  add('tactic', 'specialize', 'Uses a “for every x” fact at one particular x.');
  add('tactic', 'set', 'Gives a long expression a short name.');
  add('tactic', 'convert', 'Uses a fact that is almost the goal, leaving the small differences as new goals.');
  add('tactic', 'choose', 'Turns “for every x there is a y” into a function picking a y for each x.');
  add('tactic', 'filter_upwards', 'Combines several “eventually true” facts about large numbers.');
  add('tactic', 'sorry', 'A placeholder meaning “proof missing”. Lean accepts the file but warns loudly, and the axiom check shows <code>sorryAx</code>. A finished proof has none.');

  // Parts of the language
  add('word', 'theorem lemma', 'Starts a result: its name, what it claims (after the colon) and its proof (after <code>:=</code>). Lean will not accept it unless every step checks.');
  add('word', 'def', 'Defines a new word, such as a function or a number, so later statements can use it.');
  add('word', 'abbrev', 'A short name for something already defined.');
  add('word', 'structure', 'A record made of named fields, like a form with boxes to fill in.');
  add('word', 'inductive', 'Defines a new kind of object by listing all the ways to build one.');
  add('word', 'class instance', 'Lets Lean find standard facts automatically, for example that whole numbers can be added.');
  add('word', 'namespace', 'Puts the names that follow into a family, so <code>foo</code> inside <code>namespace Bar</code> is really <code>Bar.foo</code>.');
  add('word', 'section end', 'Opens or closes a section or namespace.');
  add('word', 'open', 'Lets the file use short names from a family instead of long full names.');
  add('word', 'variable', 'Declares names (like <code>n : ℕ</code>) that every result below may use.');
  add('word', 'import', 'Loads another file, so its definitions and results can be used here.');
  add('word', 'module public @[expose]', 'Part of Lean’s newer module system. It says which definitions other files may see. It does not change any mathematics.');
  add('word', 'private protected', 'Controls where a name can be used. It does not change the mathematics.');
  add('word', 'noncomputable', 'This definition describes a mathematical object that a computer cannot simply calculate, such as a real number given by a limit.');
  add('word', 'by', 'Starts a proof written as a list of steps (tactics). Each step changes the goal until nothing is left.');
  add('word', 'fun λ ↦ =>', 'Makes a function: <code>fun x ↦ x + 1</code> is “the function sending x to x + 1”.');
  add('word', 'let', 'Gives a value a name for the next part of the expression.');
  add('word', 'match with |', 'Looks at which shape something has and does a different thing in each case.');
  add('word', 'if then else', 'A choice: one value when the condition is true, another when it is false.');
  add('word', 'where', 'Adds helper definitions after the main one.');
  add('word', 'example', 'A result with no name, often a quick test.');
  add('word', 'set_option', 'Changes a setting, for example giving Lean more time (<code>maxHeartbeats</code>) for a big calculation. It never changes what is true.');
  add('word', '#print', '<code>#print axioms X</code> asks Lean which basic assumptions result X depends on.');
  add('word', '#check', 'Shows the exact statement of a result.');
  add('word', '#eval', 'Runs a calculation and shows the answer.');
  add('word', 'Prop', 'The type of statements: things that can be true or false and can have proofs.');
  add('word', 'Type Sort', 'The type of types, such as the type of whole numbers.');
  add('word', 'ℕ Nat', 'The natural numbers 0, 1, 2, 3, … (Lean starts at 0).');
  add('word', 'ℤ Int', 'The integers …, −2, −1, 0, 1, 2, …');
  add('word', 'ℚ Rat', 'The rational numbers (fractions).');
  add('word', 'ℝ Real', 'The real numbers.');
  add('word', 'ℂ Complex', 'The complex numbers.');
  add('word', 'Fin', '<code>Fin n</code> is the set {0, 1, …, n − 1}: a list of n labels.');
  add('word', 'Finset', 'A finite set. <code>Finset.range n</code> is {0, 1, …, n − 1}.');
  add('word', 'List', 'A list of things in order, like [3, 1, 2].');
  add('word', 'Antitone', 'Never goes up: each value is at least the next one.');
  add('word', 'Polynomial MvPolynomial', 'Polynomials in one variable, or in several variables.');

  // Symbols
  add('symbol', '∀', '“For every”. <code>∀ x, P x</code> means P holds for every x.');
  add('symbol', '∃', '“There exists”. <code>∃ x, P x</code> means some x makes P true.');
  add('symbol', '→', '“Implies”, or a function from one type to another.');
  add('symbol', '↔', '“If and only if”: both directions are true.');
  add('symbol', '¬', '“Not”.');
  add('symbol', '∧', '“And”.');
  add('symbol', '∨', '“Or”.');
  add('symbol', '≠', '“Is not equal to”.');
  add('symbol', '≤ ≥', '“At most” and “at least”.');
  add('symbol', '∈ ∉', '“Is in” and “is not in” a set or list.');
  add('symbol', '⊆', '“Is contained in”.');
  add('symbol', '∑', 'Sum: add up the values.');
  add('symbol', '∏', 'Product: multiply the values.');
  add('symbol', '⟨ ⟩', 'Angle brackets bundle pieces together, such as an object and a proof about it.');
  add('symbol', ':=', '“Is defined as” or “is proved by”. What comes after is the definition or the proof.');
  add('symbol', ':', '“Has type”. <code>n : ℕ</code> says n is a natural number; <code>h : P</code> says h is a proof of P.');
  add('symbol', '⊢', 'In Lean’s goal view: the thing still to be proved. Above it are the facts you may use.');
  add('symbol', '←', 'In <code>rw [← h]</code>: use the equation h backwards, right to left.');
  add('symbol', '·', 'A bullet point in a proof: the start of one case.');
  add('symbol', '?_', 'A hole in a proof, to be filled in by a later step.');
  add('symbol', '⁻¹', 'The inverse, such as 1/x.');
  add('symbol', '↑', 'Treat a number as living in a bigger number system.');
  add('symbol', '∘', 'Composition: do one function, then another.');
  add('symbol', '×', 'Pairs: <code>A × B</code> holds pairs (a, b).');
  add('symbol', '%', 'Remainder after division.');
  add('symbol', '∅', 'The empty set.');
  add('symbol', '≃', 'A perfect matching between two sets (a bijection).');
  add('symbol', '--', 'A comment for humans. Lean ignores the rest of the line.');
  add('symbol', '/-', 'A longer comment for humans, ending with -/. Lean ignores it.');

  // Axioms
  add('axiom', 'propext', 'Standard axiom: two statements that imply each other are equal.');
  add('axiom', 'Classical.choice', 'Standard axiom of choice: from “something exists” you may pick one.');
  add('axiom', 'Quot.sound', 'Standard axiom about quotients (grouping things into classes).');
  add('axiom', 'sorryAx', 'Appears only when a proof uses <code>sorry</code>, meaning a step is missing.');

  // ---------- Tours ----------
  // For each project: a plain lead sentence, the theorem the tour starts at,
  // and notes for chosen declarations. Notes may split a declaration into
  // parts with "at": the first line containing that text starts the part.
  var T = {};

  T['opac-001'] = {
    lead: 'For every size 5k + 4 and 7k + 5, an explicit rule moves each partition one rank class forward and returns after exactly 5 or 7 steps.',
    start: 'OPAC5',
    notes: {
      partsEq: { title: 'What counts as a partition of n', text: 'Membership in the list <code>parts n</code> means exactly this: the parts are positive, they never increase, and they add up to n.' },
      iterate: { title: 'Repeat a rule k times', text: '<code>iterate f x k</code> applies f to x again and again, k times.' },
      action: { title: 'The rule on ordinary lists', text: 'If x is a partition of n, take the step computed by <code>system</code> in DirectRank.lean. Any other list stays where it is. The Boolean s chooses the modulus: false for 5 and true for 7.' },
      Statement: { title: 'Everything that is claimed', text: 'For every partition x of n: f x is again a partition of n. After k steps the rank has grown by k modulo p. After p steps x returns, and never earlier. The two inverse laws hold. The last line says that conjugation reverses the rule.' },
      complete: { title: 'All claims at once', text: 'The proof moves the statement from lists to the type <code>Part n</code> of genuine partitions and uses <code>allCycles</code>, which was proved for the pairing construction. The only hypothesis is <code>good s n</code>: n leaves remainder 4 modulo 5, or 5 modulo 7.' },
      OPAC5: { title: 'OPAC-001 modulo 5', text: 'For every natural number k, the rule <code>turn5 k</code> satisfies the whole statement on the partitions of 5k + 4. There are no further assumptions.' },
      OPAC7: { title: 'OPAC-001 modulo 7', text: 'The same for the partitions of 7k + 5 and cycles of length seven.' }
    }
  };

  T['opac-005'] = {
    lead: 'For partitions of 5n + 4, dividing the five-core crank polynomial by 1 + z + z² + z³ + z⁴ gives nonnegative coefficients, even at fixed BG-rank.',
    start: 'opac005_fixed_bg_rank',
    notes: {
      opac005_fixed_bg_rank: { title: 'The main theorem, one BG-rank at a time', parts: [
        { at: 'theorem', text: 'For every n and every BG-rank j, Lean is asked to prove a statement about the partitions of 5n + 4 with that BG-rank (a number measuring how a partition’s boxes alternate in colour, like a chessboard).' },
        { at: '∃ H', text: 'The claim: there is a polynomial H (a <code>LaurentPolynomial</code>, which may also have negative powers of z) with two properties.' },
        { at: 'fiveCyclotomic * H', text: '<code>fiveCyclotomic</code> is 1 + z + z² + z³ + z⁴. It times H equals the crank polynomial, so the division works exactly, and <code>IsNonnegLaurent H</code> says every coefficient of H is 0 or more.' },
        { at: 'refine', text: 'The proof names H directly (<code>hPoly n j</code>, built earlier in the project), proves its coefficients are non-negative using <code>hCoeff_nonneg</code>, and then checks the multiplication coefficient by coefficient (<code>ext c</code>).' }
      ] },
      opac005_unrestricted: { title: 'All BG-ranks together', text: 'Adding up the answers for every BG-rank gives the statement for all partitions of 5n + 4 at once. The proof uses <code>choose</code> to pick an H for each rank, adds them, and checks each partition is counted once.' }
    }
  };

  T['opac-006'] = {
    lead: 'With 4k + 3 numbered chips on a number line, firing three at a time always ends in the same sorted arrangement, whatever order you fire in.',
    start: 'opac006',
    notes: {
      opac006: { title: 'The main theorem', parts: [
        { at: 'theorem opac006', text: '<code>S : MoveSeq k</code> is any legal sequence of moves with 4k + 3 chips. A move picks three chips at one site, sends the smallest one step left and the largest one step right, and leaves the middle one.' },
        { at: '(hterm', text: '<code>hterm</code> is the assumption that the game has stopped: at the end (<code>S.pos S.T</code>) every site holds at most two chips, so no move is possible.' },
        { at: '(∀ x, S.pos', text: 'First conclusion: every chip x ends at a fixed site, <code>finalSite k (groupIndex x)</code>, worked out from its label alone. So the ending never depends on the order of moves.' },
        { at: '(∀ x y', text: 'Second conclusion: if x ≤ y then chip x ends at or to the left of chip y. That is what “sorted” means.' },
        { at: 'S.T ≤', text: 'Third conclusion: the number of moves is at most a fixed total (the sum of the “odometer”, how often each site can fire). So the game always stops.' },
        { at: 'opac006_of_sigmaZeroHypothesis', text: 'The proof combines a big result proved earlier in the project with two checks of one special case, one for the game and one for its mirror image.' }
      ] }
    }
  };

  T['opac-007'] = {
    lead: 'With 4m numbered chips on a number line, firing four at a time (two left, two right) always ends in the same sorted arrangement.',
    start: 'opac007',
    notes: {
      opac007: { title: 'The main theorem', parts: [
        { at: 'theorem opac007', text: '<code>S</code> is any legal sequence of four-chip moves with 4m chips starting at the origin.' },
        { at: '(hterm', text: 'The game has stopped: every site holds at most three chips, so no move of four is possible.' },
        { at: '(∀ x, S.pos', text: 'Every chip x ends at <code>finalSite m (pairIndex x)</code>: chips 0 and 1 together, then 2 and 3, and so on, in order.' },
        { at: '∀ x y', text: 'And smaller labels never end to the right of larger ones: the chips are sorted.' },
        { at: 'refine', text: 'The proof: the first part is the lemma <code>pos_terminal_eq_finalSite</code>. For sortedness, rewrite both positions with that lemma and use that <code>finalSite</code> goes up as the pair index goes up.' }
      ] }
    }
  };

  T['opac-009'] = {
    lead: 'A product of two-row Schur polynomials is an “extreme ray” of the two-row Schur cone exactly when its factors are nested (no two interlace).',
    start: 'opac009',
    notes: {
      opac009: { title: 'The main theorem', parts: [
        { at: 'theorem opac009', text: 'For a total size N ≥ 1 and a collection A of partitions with at most two parts whose sizes add to N…' },
        { at: 'ExtremeRay N A ↔ Nested A', text: '…the product s<sub>A</sub> lies on an edge of the cone (it cannot be split as a positive mix of other products) <b>if and only if</b> A is nested.' },
        { at: 'rw', text: 'The proof rewrites the goal using White’s own formulation (proved just above) and then shows the two formulations agree.' }
      ] },
      opac009_whiteExtreme_iff_nested: { title: 'White’s formulation', text: 'The same result in White’s words. <code>constructor</code> splits the “if and only if” into two directions, each proved by a big result from earlier files.' }
    }
  };

  T['opac-012'] = {
    lead: 'David Anderson’s project covers the polynomial statement for the alternating sum. The general matrix-counting problem is separate.'
  };


  T['opac-021'] = {
    lead: 'For any permutation, two lists of numbers built from it are conjugate partitions of n: one is the other flipped along its diagonal.',
    start: 'opac021_localized_greene',
    notes: {
      opac021_localized_greene: { title: 'The main theorem', parts: [
        { at: 'theorem', text: '<code>σ : Equiv.Perm (Fin n)</code> is any permutation (shuffle) of the numbers 0 to n − 1.' },
        { at: 'Antitone (GreeneKleitman.lamStar', text: '<code>lamStar σ</code> and <code>muStar σ</code> are the “gains” of two scores built from σ. <code>Antitone</code> says each list never goes up, like the rows of a partition.' },
        { at: '(∑ i ∈ Finset.range n', text: 'Each list adds up to n, and is zero from position n on. So each is a partition of n.' },
        { at: 'IsConjugate', text: 'And the two partitions are conjugate: draw one as rows of boxes, flip it, and you get the other.' },
        { at: 'GreeneKleitman.opac021 σ', text: 'The proof is one line: it uses the theorem proved in the OPAC-022 project, which this project depends on.' }
      ] }
    }
  };

  T['opac-022'] = {
    lead: 'In Lu’s generalised Greene–Kleitman theorem, the gains of two statistics on a poset with additional structure form conjugate partitions.',
    start: 'lu_theorem_2_1',
    notes: {
      lu_theorem_2_1: { title: 'Lu’s Theorem 2.1', parts: [
        { at: 'theorem', text: '<code>D : GreeneData n</code> packs up a poset of size n with the extra data Lu’s theorem needs.' },
        { at: 'Antitone D.lam', text: 'Both lists of gains never go up…' },
        { at: '(∑ i ∈ Finset.range n, D.lam', text: '…each adds up to n and is zero from position n on…' },
        { at: '(∀ q, D.mu q', text: '…and they are conjugate: entry q of one list counts how many entries of the other are bigger than q.' },
        { at: 'opac022 D', text: 'Proved by <code>opac022</code>, the main theorem in <code>Trajectory.lean</code>.' }
      ] },
      opac021: { title: 'OPAC-021 as a special case', text: 'Lu’s Corollary 7.1 for permutations. <code>obtain</code> takes the six facts from <code>opac022</code> applied to data built from σ, and <code>exact</code> passes them on.' }
    }
  };

  T['opac-034'] = {
    lead: 'Banff quivers can always be recognised using only cuts at sources and sinks: the two definitions B and B′ describe the same quivers.',
    start: 'banff_eq_banff\'',
    notes: {
      "banff_eq_banff'": { title: 'OPAC-034: B = B′', text: '<code>IsBanff W R ↔ IsBanff\' W R</code>: a quiver R is Banff in the original sense if and only if it is Banff using only source and sink covering pairs. The two directions are the two named lemmas inside ⟨ ⟩.' },
      banff_subset_classP: { title: 'OPAC-035: every nonempty Banff quiver is in class P', text: 'Chains three inclusions together: Banff ⊆ Banff′ ⊆ P′ ⊆ P. <code>[Nonempty W]</code> says the quiver has at least one vertex.' },
      "banff_subset_banff'": { title: 'The hard direction', text: 'Proved by going through every way a quiver can be shown to be Banff (<code>IsBanff.rec</code>), and showing each one also works with source and sink cuts only.' }
    }
  };

  T['opac-035'] = {
    lead: 'Every nonempty Banff quiver belongs to class P.',
    start: 'opac035_banff_subset_classP',
    notes: {
      opac035_banff_subset_classP: { title: 'The main theorem', parts: [
        { at: 'theorem', text: '<code>W</code> is the set of vertices, finite (<code>Fintype</code>) and not empty (<code>Nonempty</code>). R is a quiver on W.' },
        { at: '(h : Banff.IsBanff', text: 'If R is a Banff quiver…' },
        { at: 'Banff.IsClassP', text: '…then R is in class P.' },
        { at: 'Banff.banff_subset_classP h', text: 'The proof is one line, using the theorem from the OPAC-034 project.' }
      ] }
    }
  };

  T['opac-018'] = {
    lead: 'Alex Chengyu Li’s proof finds a single enlargement below two that contains every projected point. <a href="../read/opac-018.html">Read the paper alongside the proof</a>.',
    start: 'publication_root_polytope_projection_lt_two',
    notes: {
      publication_root_polytope_projection_lt_two: {
        title: 'Theorem 1.1 · One scale for the whole projection',
        text: 'U is a nonzero subspace spanned by roots. The double prime takes the image of the entire polytope under orthogonal projection. Lean asks for a number κ between 1 inclusive and 2 exclusive that makes the containment true.',
        parts: [
          {at:'let Ψ :=',text:'Form Ψ from the roots that lie in U. The local instances make the root system properties of Ψ available to Lean.'},
          {at:'let rawScale',text:'Choose a dilation for each root γ. The previous theorem supplies three facts. The dilation is nonnegative, covers the projection and is at most the squared projected length divided by half the original squared length.'},
          {at:'let scale :',text:'Replace the chosen dilation by 1 for roots already in U. Keep the length estimate for all other roots.'},
          {at:'by_cases hγU',text:'A root in U projects to itself. It is already a vertex candidate for the subsystem hull, so the unscaled hull contains it.'},
          {at:'have hdata :=',text:'An outside root loses its nonzero perpendicular component. Its squared projected length is strictly smaller, so dividing by half the original squared length gives a number strictly below 2.'},
          {at:'Finset.exists_max_image',text:'There are finitely many roots. Choose a root attaining the largest scale. Its scale κ is still strictly below 2.'},
          {at:'letI : Nonempty (Φ.subsystemIndex',text:'U is nonzero and spanned by roots, so at least one root lies in U. Its scale is 1, forcing the maximum κ to be at least 1.'},
          {at:'have hrootProjection',text:'The subsystem polytope is convex and contains zero. Increasing a nonnegative dilation to κ therefore keeps every projected root inside.'},
          {at:'have hall :',text:'Take the inverse image of the enlarged polytope under projection. It is convex and contains every root. The smallest such convex set, the ambient root polytope, must lie inside it.'},
          {at:'refine ⟨κ,',text:'Return κ and both inequalities. For a point x in the image, unpack its preimage z and apply the containment just proved.'}
        ]
      },
      mem_smul_of_mem_smul_of_nonneg_le: {title:'Why a larger dilation works',text:'Write x = r z. Since r/R lies between zero and one, the point (r/R)z lies on the segment from zero to z. Scaling it by R recovers x.'},
      rootSubspace_projection_mem_smul_and_le_norm_sq_div: {title:'A witness for each root',text:'Before choosing a uniform κ, Lean produces a number r for a single root. The last inequality is the estimate in equation (7) expressed using half the squared root length.'},
      antidominant_mem_smul_and_le_norm_sq_div: {title:'Work in one chamber',text:'Choose the signs so that every simple-root pairing is nonpositive. Negating these pairings gives nonnegative coefficients, allowing the separate estimates to be added.'},
      fundamentalWeight_mem_rootPolytope_smul: {title:'Lemma 3.1 · Average the orbit',text:'Reflections in the other simple roots fix the chosen weight. Averaging the orbit leaves a vector in that direction inside the convex hull. Rescale it to recover the weight.'},
      inner_dualBasis_nonneg_of_pairwise_inner_nonpos: {title:'Lemma 2.1 · Control the cross terms',text:'The original basis has nonpositive off-diagonal inner products. The dual basis has nonnegative ones, so discarding the cross terms in the squared norm gives a lower bound.'},
      weighted_linear_le_quadratic: {title:'From (5) to (6)',text:'Each coefficient is zero or at least one, hence s ≤ s². The weights are nonnegative, so multiplication and summation preserve that inequality.'},
      rootSubspace_projection_gauge_lt_two: {title:'Strict inequality for an outside root',text:'The gauge is the smallest dilation needed to reach the projection. The squared length decreases strictly for a root outside the subspace.'}
    }
  };

  T['opac-038'] = {
    lead: 'For every sufficiently large n, some row of the symmetric group character table is negative on at least 55.9% of conjugacy classes, beating the sign row.',
    start: 'disproof',
    notes: {
      every_degree_limits: { title: 'Theorem A · limiting proportions', text: 'One family of rows works for every sufficiently large degree. Its length divided by the fourth root of n tends to 4/5. The fractions of negative entries, with zeros included or excluded, both tend to about 0.55993458. The fraction of zeros tends to zero.' },
      eventual_trace_limits: { title: 'Theorem A · representation form', text: 'This states the limiting behaviour for traces of irreducible representations. Each conjugacy class counts once.' },
      eventual_raw_and_miller: { title: 'Theorem A · comparison with sign', text: 'The comparison holds for all sufficiently large degrees. The second statistic counts the fraction of negative entries after removing zero entries.' },
      disproof: { title: 'The disproof', text: 'Two claims joined by ∧: for every b there is a size n ≥ b where some row strictly beats the sign row (<code>Schur.Winning n</code>), and so “eventually the sign row is always the maximum” is false (<code>¬Reduction.EventualMaximum</code>). The proof uses estimates proved in hundreds of earlier files.' },
      unbounded_irreducible: { title: 'The same result in standard words', text: 'For every b there is n ≥ b and an irreducible representation ρ of the symmetric group with real character such that more conjugacy classes have a negative character value than have a negative sign. Everything here is written with Mathlib’s own words, so a reader can check the statement means what it should.' }
    }
  };

  T['other-03'] = {
    lead: 'The largest share of negative entries in a row of the character table tends to 100%, and so does the largest share of zeros.',
    start: 'trace_limit',
    notes: {
      trace_limit: { title: 'The limit for negative entries', text: '<code>traceMaximum n</code> is the largest share of conjugacy classes with a negative trace, over all irreducible complex representations of the symmetric group. It tends to 1. There is no hypothesis.' },
      trace_supremum: { title: 'Never quite 100%', text: 'The number 1 is the least upper bound of these shares for n ≥ 1, and none of them is equal to 1. The trace at the identity is always positive.' },
      pattern_estimate: { title: 'The estimate for the long parts', text: 'For every set of misplaced variables the core integral has its own bound. This is the input that was missing before. The proof takes it from the contour of Other-04.' },
      maximum_limit: { title: 'The limit for zeros', text: 'A nearly square row vanishes on every class with a long cycle, and almost every class has one. So the largest share of zeros tends to 1.' }
    }
  };

  T['other-04'] = {
    lead: 'For every ratio between 0 and 1 the block rows behave as Proposition 2 of the OPAC-038 preprint says. Their share of negative entries tends to 1 − e^(−γ).',
    start: 'comparison_every_ratio',
    notes: {
      comparison_every_ratio: { title: 'Proposition 2 for each ratio', text: 'Take any 0 < γ < 1 and any rows built by the rules of Section 2 (<code>SectionTwo γ e</code>). The two constant terms then compare as claimed, with one error rate for all columns outside a vanishing share.' },
      negative_limit: { title: 'The share of negative entries', text: '<code>rawShare n (e n)</code> is the share of negative entries of the row, and zero entries do not count as negative. It tends to 1 − e^(−γ).' },
      zero_limit: { title: 'Almost no zeros', text: 'The share of zero entries of the same row tends to 0.' },
      maximum_bound: { title: 'The bound 1 − 1/e', text: 'Let γ approach 1. The largest share of negative entries in a row has lower limit at least 1 − 1/e, about 63.2%.' },
      proposition_two: { title: 'The statement of the preprint', text: '<code>PropositionTwo</code> also says that admissible rows exist for every ratio. The theorem has no hypothesis. The estimates before it use a class <code>Setup</code> for the constants, and this proof supplies it.' }
    }
  };

  T['other-20'] = {
    lead: 'A part of the answer: rows with every share of negative entries from 0 to 1 and almost no zeros, for the symmetric and the alternating groups, rows with some zeros, a limit with a real share of plus, zero and minus, balanced odd columns, two extreme kinds of rows for the alternating groups, the limits for columns with one long cycle, and the free cumulants of the limit shape. The problem itself is open.',
    start: 'every_row_share',
    notes: {
      every_row_share: { title: 'Every share from 0 to 1', text: 'Choose any share a and an allowed error ε. For every large n some irreducible representation of the symmetric group has a negative trace on a share of the classes that differs from a by less than ε, and almost no trace is zero. The set S stands for all classes, for the even ones or for the odd ones, and the same representation works for all three. Shares below 63.2% come from the block rows of Other-04, larger ones from the rows with clusters of Other-03.' },
      every_alternating_share: { title: 'Every share, for even permutations', text: 'The same theorem for the alternating group. The rows are restricted to the even permutations. About half of all classes are odd, so the shares among the even classes are what counts.' },
      edge: { title: 'Every share below 1 − 1/e', text: 'Choose a share a and an allowed error ε. For every large n some irreducible representation of the symmetric group has a negative trace on a share of the classes that differs from a by less than ε. Almost no trace is zero. The rows are the block rows of Other-04.' },
      alternating_edge: { title: 'The same for even permutations', text: 'The rows of the last theorem are restricted to the alternating group. About half of all classes are odd, so the proof first shows that the even classes alone have the same shares.' },
      some_zeros: { title: 'Rows with some zeros', text: 'Take β from 1/2 to 1 and any α below β − 1/2. For every large N there is a row with N to 2N boxes whose share of zeros lies strictly between α and β. The proof starts at the symmetric hook and walks to the single line, which has no zeros. It does not say which row it is.' },
      inside: { title: 'A limit inside the triangle', text: 'There is one number δ > 0 for infinitely many n. For each of these n some row is zero on at least a quarter of the classes, positive on at least the share δ and negative on at least the share δ. The proof assumes the opposite. Then a sum of powers changes its sign too often, and a theorem on bounded functions makes it smaller than 1, although it is a whole number different from 0.' },
      odd_long_column: { title: 'One long cycle of odd length', text: 'The cycle has about κ√(6n)/π points. Then nearly all entries of the column have a sign, and the share of negative ones is close to (1 − e^(−κ))/2. The proof writes a partition as a row of beads. The bead or the hole that lies furthest out decides the sign.' },
      even_long_column: { title: 'One long cycle of even length', text: 'Here the cycle is longer by a factor of about log n. The entry is zero when the diagram has no hook of that length. The share of zeros tends to exp(−e^(−b)), and both signs share the rest equally.' },
      column_segment: { title: 'Columns without zeros', text: 'Every share a from 0 to 1/2 is a limit for the negative entries of columns with almost no zeros. The columns come from odd_long_column.' },
      column_zero_segment: { title: 'Columns with zeros', text: 'Every number P from 0 to 1 is a limit for the share of zeros of columns, with both signs balanced. The columns come from even_long_column.' },
      shape_cumulants: { title: 'The free cumulants of the limit shape', text: 'A large random partition looks like one fixed curve. The free cumulants are a list of numbers computed from its area. Those with odd index are zero, because the curve is symmetric. Those with even index are positive. The proof follows a function along a curve in the plane. It starts at zero and only grows, and its limit is a positive multiple of the cumulant.' },
      generating: { title: 'The formula with the digamma function', text: 'The function <code>dig</code> is the logarithmic derivative of the Gamma function. The moments <code>mom</code> of the limit shape are the coefficients of log w − dig(w + 1/2) for large w. This determines all free cumulants.' },
      short_columns: { title: 'A few fixed cycles and many fixed points', text: 'ρ is a fixed list of cycle lengths, and n grows. Then almost no entry of the column is zero. The share of negative ones tends to the chance ν that a product of normal variables is negative, with one factor for each even cycle. <code>Fix.Joint</code> says that the variables have the right joint law. The proof shows that sums over the beads of a random partition follow a bell curve.' },
      odd_short_columns: { title: 'Only odd cycles', text: 'If all cycles in the list are odd, no normal variable is left. Almost every entry of the column is positive.' },
      two_even_columns: { title: 'Two different even cycles', text: 'The limit is 1/2 − arcsin(κ)/π, where κ is the correlation of the two normal variables.' },
      joint_exists: { title: 'The normal variables exist', text: 'Some probability space carries normal variables with the given covariances. So the theorem on short columns is never empty.' },
      wreath_zeros: { title: 'Almost only zero, for wreath products', text: 'G is any finite group. For every large n some irreducible representation of the wreath product of G with the symmetric group has the trace zero on almost all classes. For a group with two elements this is the Weyl group of type B.' },
      even_signed_zeros: { title: 'Almost only zero, for type D', text: 'The same for the signed permutations with an even number of minus signs.' },
      every_wreath_share: { title: 'Every share, for wreath products', text: 'G is any finite group and a is any number from 0 to 1. For every large n some irreducible representation of the wreath product has real traces, a share of negative ones close to a, and almost no zeros. A class of the wreath product is a list of partitions, one for each class of G. The proof studies a random list of this kind.' },
      every_even_signed_share: { title: 'Every share, for type D', text: 'The same for the signed permutations with an even number of minus signs. Moving one cycle of length 1 from plus to minus changes the parity and nothing else. So the even half has the same shares as the whole group.' },
      odd_column: { title: 'Odd columns are balanced', text: 'Multiply every character by the sign character. This matches the characters that are negative at an odd permutation with those that are positive there. <code>Irr</code> is the set of irreducible complex characters.' },
      alternating_negative: { title: 'Almost only negative, for even permutations', text: 'The row comes from the symmetric group (Other-03). Restricted to the alternating group it stays irreducible, because some odd trace is not zero.' },
      alternating_vanishing: { title: 'Almost only zero, for even permutations', text: 'If the restricted representation splits into two parts, one part is taken. On almost all classes both parts have half of the old trace, and half of zero is zero.' }
    }
  };

  T['stanley-05'] = {
    lead: 'Doolittle and Goeckner’s complex Ω₃ is 2-fold acyclic over every ring but cannot be cut into rank-two Boolean intervals. Two new, smaller complexes fail when the lower ends must form a subcomplex, as Stanley asked.',
    start: 'disproof',
    notes: {
      no_rank_two_partition: { title: 'No good partition exists', text: 'For every way P of cutting Ω₃ into pieces, P is not a partition into rank-two Boolean intervals. The proof gives each face a weight (<code>y</code>) and shows that no partition into such intervals can match the weights’ total.' },
      disproof: { title: 'The answer to Stanley’s Problem 5', text: '<code>¬ Problem5 K</code>: the statement of Problem 5 (for k = 2) is false, over every commutative ring K. Assume it (<code>intro h</code>), apply it to Ω₃ to get a partition P, and contradict <code>no_rank_two_partition</code>.' },
      no_closed_partition: { title: 'A short reason for smaller examples', text: 'Suppose every edge uv has a vertex x joined to u and to v, while xuv is not a face. Then no partition has lower ends that form a subcomplex. The interval of the empty face is [∅, uv]. So no lower end contains u or v, and the edges xu and xv both lie in the one interval that starts at x. Its upper end would contain xuv.' },
      small_counterexample: { title: '84 faces are enough', text: 'The complex <code>small</code> has 8 vertices and 14 tetrahedra. It is 2-fold acyclic over every commutative ring, has exactly 84 faces, and no partition of the kind Stanley asked for.' },
      ball_counterexample: { title: 'An example in ordinary space', text: 'The complex <code>ball</code> has 9 vertices, 17 tetrahedra and 100 faces. Points in ℝ³ are given for the vertices, and two faces always meet exactly in the convex hull of their common vertices.' }
    }
  };

  T['stanley-06'] = {
    lead: 'A counterexample: a Cohen–Macaulay complex with 16 vertices and 42 tetrahedra that cannot be partitioned.',
    start: 'stanley06',
    notes: {
      stanley06: { title: 'The main theorem', text: 'There exists a complex Δ on 16 vertices that is pure, Cohen–Macaulay and <b>not</b> partitionable. The proof names it, <code>C3</code>, and gives the three facts proved in other files.' },
      not_all_cohenMacaulay_partitionable: { title: 'Stanley’s conjecture is false', text: 'It is not true that every Cohen–Macaulay complex is partitionable. Assume it (<code>intro h</code>) and apply it to C3, which contradicts <code>C3_not_partitionable</code>.' }
    }
  };

  T['stanley-20'] = {
    lead: 'A counterexample to the Neggers–Stanley conjecture: a labelled poset with 10 elements whose descent polynomial does not have only real roots.',
    start: 'counterexample',
    notes: {
      num_extensions: { title: 'Counting orderings', text: 'Stembridge’s poset has exactly 113 linear extensions. Lean checks this by listing them (<code>decide +kernel</code>).' },
      W_eq: { title: 'The descent polynomial', text: 'Counting descents in those 113 orderings gives W = X² + 14X³ + 46X⁴ + 41X⁵ + 11X⁶ (the coefficients add up to 113).' },
      lag_negative: { title: 'A test that fails', text: 'A test quantity <code>lag</code> must be at least 0 for every polynomial with only real roots. At −42/25 it is negative for W.' },
      counterexample: { title: 'Not real-rooted', text: 'If W were real-rooted, <code>lag_nonneg</code> would say the test is ≥ 0, but <code>lag_negative</code> says it is &lt; 0. That is a contradiction.' },
      disproof: { title: 'The answer to Stanley’s Problem 20', text: 'It is not true that every labelled poset has a real-rooted descent polynomial: the 10-element poset is the exception.' }
    }
  };

  T['stanley-22'] = {
    lead: 'A counterexample: a claw-free graph on 12 vertices whose chromatic symmetric function has a negative Schur coefficient (−64), so it is not Schur positive.',
    start: 'first_failure',
    realAxioms: "'Stanley22.first_failure' depends on axioms: [propext, Classical.choice, Quot.sound]\n'Stanley22.second_failure' depends on axioms: [propext, Classical.choice, Quot.sound]\n'Stanley22.stanley_22' depends on axioms: [propext, Classical.choice, Quot.sound]\n'Stanley22.disproof' depends on axioms: [propext, Classical.choice, Quot.sound]",
    notes: {
      exponents: { title: 'Counting colours', text: 'Given a colouring (a list of vertex–colour pairs), this counts how many vertices got colour 0, 1, 2 and 3. It is defined case by case with <code>match</code>.' },
      alternated: { title: 'The number to compute', text: 'Adds up a contribution from every proper colouring of the graph. The result is one coefficient that would have to be at least 0 if the graph were Schur positive.' },
      negative_coefficient: { title: 'The key calculation', text: 'The coefficient is exactly −64. <code>decide +kernel</code> makes Lean’s trusted core go through all 5,376 proper colourings itself.' },
      counterexample: { title: 'The counterexample in four variables', parts: [
        { at: 'theorem counterexample', text: 'There are 12 different vertices and an adjacency A that is simple and claw-free, but not positive in four variables. (The file <code>Stable.lean</code> extends this to every number of variables.)' },
        { at: 'refine', text: 'Name the graph (<code>vertices</code>, <code>line</code>) and fill in the four easy facts. One hole <code>?_</code> is left: “not positive”.' },
        { at: 'intro h', text: '“Not positive” means “positive leads to a contradiction”, so assume it is positive and call that h.' },
        { at: 'have hnonneg', text: 'If it were positive, the coefficient would be at least 0 (<code>obstruction</code>).' },
        { at: 'rw [negative_coefficient]', text: 'Swap in the calculated value: now hnonneg says 0 ≤ −64.' },
        { at: 'exact', text: '0 ≤ −64 is false, which Lean checks with <code>decide</code>. Contradiction, so the proof is finished.' }
      ] },
      SchurPositive: { title: 'What “Schur positive” means here', text: 'A graph is Schur positive if one list of partitions with whole-number coefficients 0 or more (<code>terms</code>) gives its chromatic symmetric polynomial in <b>every</b> number of variables n. Lean compares both sides at every monomial, after multiplying by the Vandermonde determinant.' },
      full_implies_four: { title: 'From all sizes down to four variables', text: 'If a graph is Schur positive in the full sense, it is positive in four variables too. This is what lets a four-variable calculation disprove the full statement.' },
      first_failure: { title: 'The first graph is not Schur positive', parts: [
        { at: 'theorem first_failure', text: '<code>¬ SchurPositive line vertices</code>: the first graph is <b>not</b> Schur positive. ¬ means “not”.' },
        { at: 'intro h', text: 'To prove “not”, assume it is Schur positive (call that h) and reach a contradiction. Watch Lean’s goal become <code>False</code>.' },
        { at: 'have nonneg', text: '<code>full_implies_four</code> turns h into the four-variable version, and <code>obstruction</code> then says the special coefficient would be at least 0.' },
        { at: 'rw [negative_coefficient]', text: 'But that coefficient was calculated to be −64. After rewriting, the fact says 0 ≤ −64.' },
        { at: 'exact', text: '0 ≤ −64 is false (checked by <code>decide</code>), so we have a contradiction and the goal is closed. No goals are left.' }
      ] },
      second_failure: { title: 'The second graph is not either', text: 'The same argument for the second published graph, using its own calculated coefficient (−40).' },
      stanley_22: { title: 'Stanley’s Problem 22, answered', text: 'There exist 12 different vertices and a simple, claw-free graph on them that is not Schur positive. The proof just puts together the pieces: the graph, its facts and <code>first_failure</code>.' },
      disproof: { title: 'The conjecture is false', text: 'It is <b>not</b> true that every simple claw-free graph is Schur positive. Assume it is (<code>rintro h</code>), take the graph from <code>stanley_22</code> and apply h to it: contradiction.' }
    }
  };

  T['stanley-24'] = {
    lead: 'For a real matrix whose columns only go up, the polynomial per(xJ + A) has only real roots, with leading coefficient n!.',
    start: 'stanley24',
    notes: {
      columnPoly: { title: 'The column permanent', text: 'The permanent of the matrix with entries zⱼ + aᵢⱼ, a polynomial in n variables. A permanent is like a determinant but with every sign +.' },
      stanley24: { title: 'Stanley’s Problem 24', parts: [
        { at: 'theorem stanley24', text: 'A is any real n × n matrix…' },
        { at: '(hA', text: '…whose columns are weakly increasing: going down a column, entries never get smaller.' },
        { at: 'diagonalPermanent A ≠ 0', text: 'Then per(xJ + A) is not the zero polynomial, it <code>Splits</code> (all its roots are real), and its top coefficient is n!.' },
        { at: 'have hcoeff', text: 'First the leading coefficient n!, which also shows the polynomial is not zero.' },
        { at: 'refine Polynomial.Splits', text: 'For real roots: every root over ℂ must have imaginary part 0. If it did not, real stability (proved earlier) would be broken, either by the root or by its mirror image.' }
      ] }
    }
  };

  T['other-01'] = {
    lead: 'The exact diameter of the rectangular Miura-ori flip graph in Gupta’s height-function model.',
    start: 'diam_flipGraph',
    notes: {
      diam_flipGraph_eq_Dmn: { title: 'Theorem 5.2', text: 'The diameter of the flip graph equals D(m, n), a number defined earlier by a formula over the grid.' },
      flipGraph_connected: { title: 'Every pattern can reach every other', text: 'The flip graph is connected: any fold pattern can be turned into any other by flips.' },
      diam_flipGraph: { title: 'Theorem 1.2, the exact diameter', parts: [
        { at: 'theorem diam_flipGraph', text: 'For grids with m, n ≥ 2…' },
        { at: '((flipGraph m n).diam', text: '…the diameter equals (r/12)(3s² + r² − 4 + 3ε), where r = min(m, n), s = max(m, n) and ε is 1 when m + n is odd, 0 otherwise. Lean works in ℚ here so it can divide by 12.' },
        { at: 'rw [diam_flipGraph_eq_Dmn', text: 'Replace the diameter by D(m, n), then split into the cases n ≤ m and m ≤ n and use the closed formula for D with <code>linarith</code>.' }
      ] }
    }
  };

  T['other-02'] = {
    lead: 'For exactly eight flips, every leftover count is a polynomial of total degree at most five once both sides are at least 7.',
    start: 'degree_eight',
    notes: {
      GuptaInputs: { title: 'The list of quoted results', text: 'A <code>structure</code> listing the facts that the paper takes from Gupta, and the paper’s Theorem 3.1. The project first used it as an assumption. <code>guptaInputs</code> in Final.lean now proves every item.' },
      TransferTables: { title: 'The two tables', text: 'The numbers in Tables 1 and 2 of the paper. <code>transferTables</code> in Final.lean proves that every one is right.' },
      guptaInputs: { title: 'Every quoted result, proved', text: 'Each line names one item of the list and gives its proof. Nothing is assumed.' },
      transferTables: { title: 'Both tables, proved', text: 'Table 1 comes from the exact formula. Table 2 comes from counts that Lean’s kernel worked out itself with a program proved correct in Tree.lean.' },
      degree_eight: { title: 'Theorem 1.1, the main result', parts: [
        { at: 'theorem degree_eight', text: 'Take any split a + b = 8 with 1 ≤ a ≤ b. Those are the only conditions.' },
        { at: '(∃ P : MvPolynomial', text: 'On m, n ≥ 7 the remainder R agrees with one polynomial P of total degree at most 5…' },
        { at: '(∀ m, 2 ≤ m', text: '…and on each boundary row and column it agrees with a polynomial of degree at most 5.' },
        { at: 'degree_eight_remainder_bound', text: 'The proof feeds <code>guptaInputs</code> and <code>transferTables</code>, both proved above, into the paper’s own argument.' }
      ] },
      degree_eight_remainder_bound: { title: 'The paper’s argument, from its inputs', parts: [
        { at: 'theorem degree_eight_remainder_bound', text: 'This earlier version takes <code>(H : GuptaInputs) (T : TransferTables)</code>. Final.lean proves both and removes them.' },
        { at: 'obtain', text: 'The proof takes the coefficient form, <code>remainder_bound</code>, and turns lists of coefficients into actual polynomials.' }
      ] }
    }
  };

  window.LEAN_GLOSSARY = G;
  window.LEAN_TOURS = T;
})();
