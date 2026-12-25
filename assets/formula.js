// Follow the structure produced by the maths typesetter. Nothing leaves the browser.
(() => {
'use strict';
const clean=s=>String(s||'').replace(/[\u200b\u2060-\u2064]/g,'').replace(/\s+/g,' ').trim();
const short=(s,n=230)=>s.length>n?s.slice(0,n-1).replace(/\s+\S*$/,'')+'…':s;
const escape=s=>String(s).replaceAll('&','&amp;').replaceAll('<','&lt;').replaceAll('>','&gt;');
const normal=s=>clean(s).normalize('NFC').replace(/\s/g,'').replaceAll('−','-');
const greek=Object.fromEntries([...('αβγδεζηθικλμνξοπρςστυφχψω')].map((c,i)=>[c,'alpha beta gamma delta epsilon zeta eta theta iota kappa lambda mu nu xi omicron pi rho sigma sigma tau upsilon phi chi psi omega'.split(' ')[i]]));
const nameOf=s=>greek[s.toLowerCase()]||s;
const ops={
 '=':['equals','Both sides give the same value. In a definition, the right side tells you how to compute the left.'],
 '≠':['is different from','Equality is excluded.'],
 '≡':['is equivalent to','With a modulus, both sides give the same remainder. In an identity, they agree throughout the stated range.'],
 '≈':['is approximately','The right side gives an estimate.'],
 '∼':['is related to','In an asymptotic comparison the ratio tends to one. In a graph this can mark adjacency.'],
 '∝':['is proportional to','The two expressions differ by a constant factor.'],
 '<':['is less than','The left side is strictly smaller. Equality fails the test.'],
 '>':['is greater than','The left side is strictly larger. Equality fails the test.'],
 '≤':['is at most','The left side cannot exceed the right. They may be equal.'],
 '≥':['is at least','The left side reaches or exceeds the right. They may be equal.'],
 '≪':['is bounded above in order by','In estimates a constant multiplier on the right is allowed. Check which parameters it can depend on.'],
 '≫':['is bounded below in order by','In estimates the left dominates a positive constant times the right.'],
 '≍':['has comparable size to','Each side is bounded by a constant times the other in the stated range.'],
 '+':['plus','Combine the quantities by addition.'],
 '−':['minus','Between two values this subtracts the second from the first. Before one value it reverses the sign.'],
 '±':['plus or minus','Consider the two possible signs.'],
 '×':['times','For numbers, multiply. For sets, choose one element from each. For dimensions, read “by”.'],
 '⋅':['times','A centred dot often indicates multiplication. Between vectors it can denote a dot product.'],
 '÷':['divided by','Share the left number into as many equal parts as the right number says.'],
 '/':['divided by','For numbers divide the left quantity by the right. For spaces or groups this can form a quotient.'],
 '!':['factorial','For a positive integer, multiply every integer from one up to it. For example, 4! = 24. The empty product 0! is one.'],
 '∑':['sum','Make one copy of the term for each allowed choice of the index and add them.'],
 '∏':['product','Make one copy of the factor for each allowed choice of the index and multiply them.'],
 '∫':['integral','Accumulate contributions over the indicated range. A differential such as dx names the variable.'],
 '∂':['partial derivative','For a derivative, vary the indicated input and hold the others fixed. On sets this may instead denote the boundary.'],
 '∞':['infinity','There is no finite endpoint. In a limit, consider arbitrarily large values.'],
 '∈':['belongs to','The item on the left is a member of the collection on the right.'],
 '∉':['does not belong to','The collection on the right excludes this item.'],
 '⊆':['is contained in','Every element of the first set lies in the second. They may be equal.'],
 '⊂':['is a subset of','Every member on the left occurs on the right. Some authors also require the sets to differ.'],
 '⊇':['contains','All the elements of the right set lie in the left one. Equality is allowed.'],
 '⊃':['contains','The set on the left includes all members of the set on the right.'],
 '∅':['empty set','A collection with no members. Its size is zero.'],
 '∪':['union','Keep anything in either set. Repeated elements count once.'],
 '∩':['intersection','Keep only the elements common to both sets.'],
 '∖':['with these elements removed','Keep members of the first set that are absent from the second.'],
 '⋃':['union','Combine all the indicated sets, keeping each member once.'],
 '⋂':['intersection','Keep only elements present in every indicated set.'],
 '⊢':['is a partition of','For integer partitions, the parts on the left add up to the number on the right.'],
 '#':['the number of','Count the members of the following set.'],
 '∀':['for every','The statement must hold for every allowed choice.'],
 '∃':['there exists','At least one allowed choice must make the condition true.'],
 '⇒':['implies','Whenever the left statement holds the right follows. Reversing the direction needs a separate argument.'],
 '⇔':['if and only if','Both implications hold. Each condition is enough to establish the other.'],
 '→':['goes to','For a function, follow inputs to the target space. In a limit, the first quantity approaches the second.'],
 '↦':['maps to','The rule takes this input to the output on the right.'],
 '←':['comes from','Follow the arrow from the right towards the left.'],
 '↔':['corresponds to','Read the relationship in both directions.'],
 '⊗':['tensor product','Combine two algebraic objects, respecting linearity in each input.'],
 '⊕':['direct sum','Assemble independent components so that each part can be recovered uniquely.'],
 '∘':['composed with','For functions, apply the right function first, then use its output on the left.'],
 '|':['vertical bar','Paired bars measure size, absolute value or determinant depending on the object. A single bar can introduce a condition or mean “divides”.'],
 '∣':['divides','For integers, the right quantity is a multiple of the left. In a set description this bar can mean “such that”.'],
 '‖':['norm','Paired double bars measure the size of the enclosed object.'],
 '…':['and so on','Continue the visible pattern up to the stated endpoint, if any.'],
 '′':['prime mark','This distinguishes a related object. For a partition it commonly exchanges rows and columns. For functions it can mean a derivative.'],
 '%':['per cent','Divide this number by one hundred to get its share of the whole.'],
 ':':['such that','In a set, this introduces the membership test. After a function name it introduces the domain and target.'],
 ',':['comma','Separates entries, arguments or conditions.'],
 ';':['separator','Separates groups of inputs or different parts of the statement.'],
 'lim':['limit','Follow the values as the input approaches the indicated target.'],
 'log':['logarithm','This converts multiplication into addition. The base is determined by the convention in the paper.'],
 'exp':['exponential','Raise Euler’s number e to the given input.'],
 'max':['maximum','Take the greatest allowed value.'],
 'min':['minimum','Take the least allowed value.'],
 'det':['determinant','Combine the permutation products with alternating signs. In a two by two matrix subtract the off-diagonal product from the diagonal product.'],
 'sgn':['sign','For a permutation, the sign is positive one for even parity and negative one for odd parity.'],
 'ℤ':['integers','All whole numbers, including zero and negative values.'],
 'ℝ':['real numbers','All points on the number line.'],
 'ℚ':['rational numbers','Ratios of integers with a nonzero denominator.'],
 'ℂ':['complex numbers','Numbers with real and imaginary parts.'],
 'ℕ':['natural numbers','Counting numbers. Check the author’s convention on including zero.']
};
for(const [a,b] of Object.entries({'-':'−','⩾':'≥','⩽':'≤','⋯':'…','⟶':'→','⟹':'⇒','⟺':'⇔','⟼':'↦','·':'⋅','∗':'×','∥':'‖'}))ops[a]=ops[b];
for(const [left,right,label,detail] of [
 ['(',')','parenthesis','Groups an expression or encloses the inputs to a function.'],
 ['[',']','square bracket','Groups a range or list. Before a series the brackets can select a coefficient.'],
 ['{','}','brace','Encloses a collection or the rule describing its members.'],
 ['⟨','⟩','angle bracket','Encloses a pairing, an inner product or a generated object.'],
 ['⌊','⌋','floor','Round down to the greatest integer no larger than the input.'],
 ['⌈','⌉','ceiling','Round up to the least integer no smaller than the input.']
]){ops[left]=['opening '+label,detail];ops[right]=['closing '+label,detail]}
const size='The size parameter. Its allowed values are fixed by the surrounding statement.';
const partition='A partition, a list of positive integers in decreasing or equal order. Its parts specify the row lengths of a diagram.';
const perm='A permutation, a rearrangement in which each label occurs exactly once.';
const contexts={};
function paper(ids,defs){for(const id of ids.split(' '))contexts[id]=defs}
paper('opac-038',{λ:'The partition labelling the character-table row under study.',μ:'The partition describing a cycle type, hence a column of the character table.',n:'The number of objects being permuted. The parts of each row and column label add to this number.',χ:'The character. Its upper label picks the row and its argument picks the column.',N:'With a minus subscript this counts negative entries in a row.',p:'In p(n), count all partitions of n, one for each column.',q:'In q(n), count partitions of n into distinct odd parts.',S:'With subscript n, the group of permutations of n objects.'});
paper('opac-002 opac-003 opac-004',{n:'The integer being partitioned, or the integer parameter in a progression of partition sizes.',p:'In p(n), the number of partitions of n. For example p(4) is five.',z:'A variable whose exponent tracks a partition statistic such as rank or crank.',q:'The series variable whose powers record partition size.',λ:partition});
paper('opac-005',{j:'The specified BG-rank, the difference between the two checkerboard counts.',n:'The parameter that determines the partition size 5n + 4.',z:'The power of z records a five-core crank value.',K:'The polynomial counting partitions by crank for fixed size and BG-rank.'});
paper('opac-008',{Gr:'The Grassmannian, the space of all subspaces of a specified dimension inside a fixed space.',k:'In Gr(k,N), the dimension of each subspace.',N:'In Gr(k,N), the dimension of the ambient space.',λ:partition});
paper('opac-009',{Λ:'The ring of symmetric functions.',h:'With an index i, the complete homogeneous symmetric function of degree i.',N:'The total size of the indexing collection.',λ:partition});
paper('opac-012',{q:'The formal variable. Collect equal powers to test the sign of each coefficient.',i:'In the alternating sum this counts how many factors have been removed.',k:'The upper index of the binomial choice in the alternating sum.',m:'The starting size of the q-factorial in the alternating sum.'});
paper('opac-017 opac-017b',{π:perm,λ:partition,Des:'The set of positions at which the next value is smaller.',cDes:'A cyclic descent set also allows the position at the seam between the last and first entries.'});
paper('opac-020 opac-020b',{λ:partition,μ:'A second partition indexing a representation or symmetric function.',s:'With a shape as subscript, the Schur function for that shape.'});
paper('opac-021 opac-022',{P:'The partially ordered set. Some pairs of elements may be incomparable.',k:'In the Greene invariants this is the number of disjoint sequences allowed.',A:'In the opening theorem A with index k is the largest total length of k disjoint chains.',D:'In the opening theorem D with index k is the largest total length of k disjoint antichains.'});
paper('opac-030 opac-030b stanley-14',{μ:partition,q:'One of the two weights in the Macdonald polynomial. Compare its exponent with the statistic exchanged under transposition.',t:'The second weight. The symmetry exchanges the roles of q and t.',inv:'The inversion statistic of a filling.',maj:'The major index statistic of a filling.'});
paper('opac-031',{Ω:'With subscript n, the algebra containing both commuting and anticommuting variables.',n:'The number of variables in each of the two families.',θ:'In a monomial this labels an anticommuting variable. Swapping two of these changes the sign.'});
paper('opac-033 opac-034 opac-035',{Q:'A quiver, a graph whose edges carry arrows.',ℬ:'The Banff class of quivers.',ℒ:'The Louise class of quivers.',μ:'With a vertex index this denotes mutation at that vertex.'});
paper('stanley-01 stanley-01b stanley-02 stanley-04 stanley-05 stanley-06 stanley-07',{Δ:'The underlying collection of faces or cones. The local definition specifies the complex or fan.',d:'A dimension parameter. A complex of dimension d minus one has d vertices per maximal face when pure.',h:'An indexed h-entry is a transformed face count.',f:'An indexed f-entry records a face count using the dimension or rank convention in this paper.'});
paper('stanley-11 stanley-11b',{u:perm,v:perm,w:perm,c:'The structure constant counts the contribution of the output label to the product.'});
paper('stanley-13',{n:'The number of points, with multiplicities included.',λ:partition,μ:partition,q:'A variable recording one grading.',t:'A variable recording the other grading.'});
paper('stanley-15',{W:'The Coxeter group generated by the simple reflections.',S:'In the pair (W,S), the specified simple reflections.',w:'A group element, representable by a word of reflections.'});
paper('stanley-17 stanley-18 stanley-19 stanley-19b',{A:'In the immanant formula, the input square matrix.',w:perm,λ:partition,Imm:'An immanant, a weighted sum of products that pick one entry per row and column.',S:'In S with subscript n, the group of all permutations of n labels.',f:'In an immanant this assigns the weight for a permutation.',a:'With two indices, an entry at the given row and column.'});
paper('stanley-21',{Γ:'The graph whose proper colourings are counted.',q:'A weight recording the ascent statistic.',e:'With a partition index, a product of elementary symmetric functions.'});
paper('stanley-23',{G:'The graph whose independent vertex sets we count.',I:'The independence polynomial. Each independent set contributes one monomial.',x:'An accounting variable. Its exponent records how many vertices were selected.',k:'In the coefficient formula, the number of vertices selected.',a:'With index k and argument G, the number of independent sets of size k in G.'});
paper('stanley-24',{A:'The matrix with ordered columns.',n:'The number of rows and columns in the square matrix.',per:'The permanent adds one product for each permutation, with no alternating signs.'});
paper('stanley-25 stanley-25b',{M:'The matroid, an abstraction of which subsets are independent.',E:'The ground set of elements of the matroid.',r:'A rank, measured by the size of a largest independent subset.',W:'Here the indexed Whitney numbers of the second kind count flats by rank.'});
paper('other-18',{k:'The required number of equally spaced terms of a single colour.',N:'The length of the interval being coloured, from 1 through N.',w:'The two-colour van der Waerden number, the first length forcing the requested progression.'});
// A few statements benefit from a worked interpretation including a small instance.
paper('opac-006 opac-007',{k:'In the firing notation k is a site on the number line.',j:'In a firing label the index j counts backwards from the last firing at that site.',n:'The total number of chips.'});
paper('other-01 other-02',{m:'One dimension of the rectangular crease pattern.',n:'The other dimension of the rectangular crease pattern.',E:'With subscript eight, this counts patterns with exactly eight possible flips.'});
paper('other-05',{x:'In a comparison of elements x and y, x is the first element of the ordered pair.',y:'The second element of the pair being compared.',Q:'In the poset notation this names a partially ordered set.'});
paper('other-06',{A:'The input matrix.',Φ:'The score formed from the row sums, column sums and permanent.',r:'With row index i, the sum of the entries in row i.',c:'With column index j, the sum of the entries in column j.',n:'The order of the square matrix.'});
paper('other-07 other-17 stanley-22',{G:'The graph being studied.',H:'A second graph, often a target or subgraph.',V:'In V(G), the collection of vertices of G.',E:'In E(G), the collection of edges of G.',v:'In a graph, a particular vertex.'});
paper('other-08',{v:'In the speed notation, the list of velocities of the runners.',t:'Time elapsed. Multiplying by speed gives distance travelled.'});
paper('other-09',{n:'The number of distinct symbols to permute.'});
paper('other-10',{n:'The number of stamps in the strip.',t:'In t(n), the number of ways to fold the strip.'});
paper('other-11',{n:'The side length of the square grid.',D:'In D(n), the largest number of points that can be placed with no three on a line.'});
paper('other-12',{N:'The number of terms of the arithmetic progression.',q:'In the progression notation, the common difference between consecutive terms.',a:'The starting parameter of the arithmetic progression.',Q:'The count of square values, maximised over progressions when only N is supplied.'});
paper('other-13 other-14 other-15',{F:'In the set-family notation this is a collection of sets.',V:'The underlying set of vertices.',E:'In a hypergraph this is the collection of edges, each of which is a set of vertices.'});
paper('other-16',{A:'In the opening notation the set of n labelled elements.',D:'In D(n), the Dedekind number, counting monotone Boolean functions on n inputs.'});
paper('other-19',{n:'In the walk count, the number of steps.',c:'With index n, the count of walks of n steps.',γ:'The critical exponent describing the power-law part of the count.'});
paper('stanley-20',{P:'The partially ordered set.',p:'In [p], the number of labels.',π:perm});
Object.assign(contexts['opac-002'],{R:'In R(ζ,q), the generating function for partition ranks.',N:'In N(m,n), the number of partitions of n with rank m.',m:'In the rank counts this is the requested rank.',ζ:'The exponent of zeta records the rank or crank.'});
Object.assign(contexts['opac-020'],{r:'In the plethysm formula this nonnegative integer sets the row size and bounds the allowed first part of λ.'});
Object.assign(contexts['opac-030'],{H:'With a tilde and a partition label this is a modified Macdonald polynomial.',T:'In the filling notation, a diagram populated with entries.'});
Object.assign(contexts['opac-031'],{grFrob:'The graded Frobenius characteristic records representation multiplicities together with degrees.',SR:'With index n, the quotient called the superspace coinvariant ring.',SI:'With index n, the ideal generated by the positive-degree invariants.'});
Object.assign(contexts['stanley-23'],{V:'In V(G), the set of all vertices of G.',X:'In X ⊆ V(G), a selection of vertices from G.',u:'A vertex of the graph.',v:'A vertex of the graph.'});
Object.assign(contexts['other-18'],{p:'In the prime factor construction, a prime number.',s:'In the displayed sum over primes, their total.',Q:'In the product over primes, the product of the factors 2 raised to p, minus one in each factor.'});
Object.assign(ops,{
 '⊊':['is a proper subset of','Every member on the left is on the right, and the right set has at least one more member.'],
 '≔':['is defined as','The right side specifies the meaning of the name on the left.'],
 '↪':['embeds into','Distinct inputs have distinct images.'],
 '≅':['is isomorphic to','The two objects have the same structure after a suitable relabelling.'],
 '∧':['and','For statements both must hold. In a lattice take the greatest common lower bound.'],
 '∨':['or','For statements at least one must hold. In a lattice take the least common upper bound.'],
 '⊥':['perpendicular','In an inner product space this indicates orthogonality.'],
 '∼':['is related to','In asymptotic notation the ratio tends to one. For random variables this can specify a distribution. In a graph it can mean adjacency.'],
 '≺':['precedes','The first element comes before the second in the specified order.'],
 '≻':['follows','The first element comes after the second in the specified order.'],
 '∇':['nabla','This names an operator. Its action depends on the space on which the author defines it.'],
 'deg':['degree','For a polynomial look for the highest power. For a graph vertex count the incident edges.'],
 'sin':['sine','The vertical coordinate of the point at the given angle on the unit circle.'],
 'cos':['cosine','The horizontal coordinate of the point at the given angle on the unit circle.'],
 'dim':['dimension','The number of vectors in a basis of the space.'],
 'ker':['kernel','All the inputs that the map sends to zero or to the identity.'],
 'mod':['modulo','Compare remainders after division by the stated modulus.'],
 'gcd':['greatest common divisor','The largest positive integer dividing all the listed integers.'],
 'ln':['natural logarithm','The power to which e must be raised to get the input.'],
 'ℙ':['probability','In probability notation, the chance of the event inside the brackets.'],
 '𝔼':['expectation','The average value weighted by the probabilities of the possible outcomes.']
});

ops[':=']=ops['≔'];ops['=:']=['defines','The left side gives the meaning of the shorthand on the right.'];
const readings=[
 ['opac-005',/^Ψ\(u,z,q\)=/,'For each size parameter n and BG-rank j, multiply the corresponding crank polynomial by q to the power n plus one and u to the power j. Add over all pairs.','This combines the separate polynomials into a single series. Reading the coefficient at a chosen pair of powers isolates the size and BG-rank needed for the proof.'],
 ['opac-017',/^Q\(A\)/,'Each object in the collection contributes one fundamental quasisymmetric function. Its descent set determines which function to include.','Grouping terms with identical descent sets records how frequently each descent pattern occurs.'],
 ['other-05',/^Di=\{u/,'List the elements that have to come before i. Give element u the value two to the power u minus one and add those values.','The sum encodes the predecessor set in binary. Each position records whether one particular predecessor belongs to it.'],
 ['other-19',/^C\(x\)=∑/,'For every length n, multiply the number of walks by x to the power n and add. The following expression describes the behaviour near the critical point.','The generating function connects the growth of the walk counts to the way a function behaves near a singularity.'],
 ['stanley-15',/^H.*x=∑/,'Rewrite the underlined basis element using ordinary basis elements indexed by y at or below x. The coefficients record the change of basis.','The positivity question concerns the signs of the polynomial coefficients in this expansion.'],
 ['stanley-20',/^W\(P,t\)=∑/,'Take every linear extension of the partial order. Give it a power of t equal to its number of descents and add the terms.','This turns a list of descent counts into a polynomial whose zeros can be tested. The coefficient of t squared counts the extensions with exactly two descents.'],
 ['opac-002',/^R\(ζ,q\).*∑/,'For every partition size n and rank m, attach the count N(m,n) to the term ζ raised to m times q raised to n. The next expression groups the terms by size.','The same series can be read in two ways. Fix a power of q to study one size, then read the powers of ζ to compare ranks within that size.'],
 ['opac-008',/^\|λ\|=∑/,'Add the lengths of the rows of λ. The result is the total number of boxes.','This fixes the meaning of size. The shape (4, 2, 1) has three rows but size seven.'],
 ['opac-009',/^Λ=ℝ\[h/,'Build symmetric functions as polynomials with real coefficients in the complete homogeneous functions h₁, h₂ and so on.','This sets the space in which products and positive linear combinations will be compared.'],
 ['opac-017',/^\[n\].*1.*n\}/,'The bracketed n names the set of integers from 1 through n.','These are the available positions. For example, [3] consists of 1, 2 and 3.'],
 ['opac-020',/^λ1≤r\+1/,'The first row of λ can contain at most r plus one cells.','Since the rows never increase in length, the whole diagram fits within r plus one columns. This limits which partitions the result covers.'],
 ['opac-031',/^SRn=Ωn\/SIn/,'Start with the superspace ring and identify elements whose difference belongs to the ideal of invariants.','The quotient discards the information carried by these relations. The Hilbert series counts what remains degree by degree.'],
 ['opac-033 opac-034 opac-035',/^B=B[′']/,'The ordinary Banff class and the class defined by the restricted test contain exactly the same quivers.','It is enough to find the special source or sink choices. The equality does not settle the separate comparison with the Louise class.'],
 ['other-06',/^Φ\(A\)=∏/,'Multiply the row sums together. Add the product of all column sums, then subtract the permanent.','The result is one score for the entire matrix. The optimisation problem compares that score across admissible matrices.'],
 ['other-09',/^∑i=1ni!/,'Add the factorials from one through n. For three symbols the total is 1 + 2 + 6 = 9.','The sum gives the length of the familiar recursive construction. A construction supplies an upper bound for the shortest possible length.'],
 ['other-11',/^D\(n\)=2n/,'The best arrangement has twice as many points as the grid has rows.','Three points in one row would form a line. To attain this upper bound, every row must contain exactly two points.'],
 ['other-12',/^Q\(N\)=max/,'Look at every allowed start and nonzero step. Keep the largest number of square terms in a progression of length N.','This defines the extremal count. A bound on one chosen progression alone cannot prove an upper bound for the maximum.'],
 ['stanley-02',/^hk=∑/,'For each index i at least k, weight the face count by the number of ways to choose k from i. Alternate signs as i increases and add.','This change of coordinates converts the face counts into the h-entry that is compared with its neighbours.'],
 ['stanley-05',/^f\(Δ,t\)=∑/,'Give each face one power of t for every vertex it contains and add the resulting terms.','Grouping equal powers counts faces by size. The empty face contributes the constant term.'],
 ['stanley-07',/^pn\(Δ\)=∑/,'Collect the h-entries as coefficients of powers of t. The exponent k picks the entry with index k.','The polynomial keeps the entire list together. Comparing coefficients recovers a statement about individual degrees.'],
 ['stanley-18',/^det\(M\)=∑/,'Choose one entry per row and column, multiply them and attach the sign of the permutation. Add all the signed products.','The determinant gives a familiar case of the immanant. Replacing the permutation sign by other weights gives the more general problem.'],
 ['stanley-19',/^df\(x\)=∑/,'For each permutation pick one entry in every row and column. Multiply those entries by the weight f of the permutation and add.','This defines the immanant. Changing f changes how the same products contribute to the final sign.'],
 ['stanley-21',/^XΓ.*=∑/,'Express the graph’s colouring function as a sum of elementary symmetric functions, one for each partition of n.','The coefficients in this expansion are the quantities whose nonnegativity matters. Positive counts in a different basis would not be enough.'],
 ['stanley-22',/^\[s.*=-64/,'The coefficient of the Schur function indexed by four rows of length three is negative sixty-four.','Schur positivity requires every coefficient to be nonnegative. This single negative coefficient is enough for a counterexample.'],
 ['stanley-23',/^X[⊆⊂]V\(G\)/,'Choose some vertices of G and call that collection X.','This sets the scope of the vertex choice. Any additional restrictions on the selected vertices come from the surrounding argument.'],
 ['stanley-24',/^Zn=diag/,'Put z₁ through zₙ down the main diagonal of a square matrix. All other entries are zero.','Keeping the variables separate lets the argument track the contribution from each position before specialising the variables.'],
 ['stanley-25',/^χM\(λ\)=∑/,'Visit each subset of the ground set. Use a plus sign for even size and a minus sign for odd size. The exponent is its corank.','Collecting equal powers gives the coefficients of the characteristic polynomial. Their absolute values form one of the sequences under study.'],
 ['other-18',/^s=∑.*Q=∏/,'Add the primes in the chosen set to get s. For Q, compute two to the power p minus one for each prime p, then multiply those results.','These parameters combine several prime-based constructions. For primes 2 and 3 the sum is 5 and the product is 3 × 7 = 21.'],
 ['opac-038',/^N-\(λ\)=#/,'Fix row λ. Visit each column μ once and count it only if its character value is strictly negative. A zero contributes nothing.','This defines the score being maximised. For a row with entries −2, 0, 3, −1 the score is 2, even if the columns represent different numbers of permutations.'],
 ['opac-038',/^\(p\(n\)-q\(n\)\)\/2$/,'Subtract the number of distinct odd partitions from the total number of partitions, then halve the difference.','This is the sign row’s negative count. It supplies the benchmark another row must beat.'],
 ['opac-002',/^p\(n\)2≥p\(n-1\)p\(n\+1\)/,'Square the middle partition count. It is at least the previous count times the next one for the stated range of n.','This is the log-concavity test. Dividing by the two positive counts p(n) and p(n−1) says that the successive growth ratio cannot increase.'],
 ['opac-005',/^\[5\]z=1\+z/,'Add the five consecutive powers of z, starting with the constant 1 and ending with the fourth power.','This defines the factor the authors divide out. At z = 1 the five terms sum to five. The proof asks about every coefficient after division.'],
 ['opac-012',/^∑i=0k\(-1\)i/,'For each i from zero through k, choose i of the k positions and multiply that count by the q-factorial of m minus i. Alternate plus and minus, starting with plus.','The paper tests the sign at every power of q after these cancellations. For k = 2 the three weights are 1, −2 and 1.'],
 ['opac-030',/H.*μ.*q,t.*=.*H.*t,q/,'Transpose the diagram and interchange q and t. The resulting weighted sum is unchanged.','The bijection explains this equality by matching fillings whose two statistics trade places.'],
 ['stanley-11',/u.*v=∑.*w/,'Multiply the two Schubert polynomials indexed by u and v. In the expansion each possible output w comes with its own coefficient.','The coefficient for a chosen w is exactly the quantity the multiplication rule must recover.'],
 ['stanley-17',/^Immf\(A\)=/,'Take each permutation w. In row i pick column w(i). Multiply the selected entries, weight the product by f(w) and add over all permutations.','This defines the immanant. Because a permutation uses every column once, each product contains one entry from every row and column.'],
 ['stanley-23',/^I\(G,x\)=/,'Count independent sets separately for each size k. Multiply each count by x to the power k and add the terms.','This packages the graph into one polynomial whose roots the proof studies. For a single edge there are one empty set and two singletons, giving 1 + 2x.'],
 ['other-18',/^w\(k\)≥/,'The first length forcing a one-colour progression of k terms is at least the displayed quantity. The small correction tends to zero as k grows.','This is a lower bound. A colouring that avoids the progression demonstrates how long the interval can be before success is forced. It does not determine the exact seven-term threshold.']
];
Object.assign(contexts['opac-033'],{'𝒫':'Class P, built from one-vertex quivers by mutation and triangular extension.'});
Object.assign(contexts['opac-009'],{s:'In a Schur product the subscript specifies which shapes contribute.',A:'A multiset of one-row or two-row factors when indexing a Schur product.'});
Object.assign(contexts['other-18'],{'𝒫':'The set of primes used in the sum and product.'});
Object.assign(contexts['other-06'],{per:'The permanent sums the products obtained by picking one entry per row and column.'});
Object.assign(contexts['stanley-21'],{λ:partition,X:'With a graph subscript this denotes the generating function for proper colourings.'});
Object.assign(contexts['stanley-25'],{χ:'With a matroid subscript this denotes its characteristic polynomial.',λ:'In the characteristic polynomial this variable records the corank through its exponent.'});
Object.assign(contexts['opac-005'],{Ψ:'The joint generating function. Its powers of q, u and z keep track of the size parameter, BG-rank and crank respectively.',u:'In the joint series, the exponent on u records the BG-rank.'});
Object.assign(contexts['opac-017'],{'𝒬':'The sum of fundamental quasisymmetric functions indexed by the descent sets of the objects being counted.'});
Object.assign(contexts['other-05'],{D:'In D with index i, collect the elements strictly below i in the given order.'});
Object.assign(contexts['other-17'],{excess:'The graph statistic formed by summing the indicated local differences over vertices.'});
Object.assign(contexts['other-19'],{'𝒞':'In 𝒞(x), the generating function for the numbers of walks of each length.'});
Object.assign(contexts['stanley-20'],{W:'In W(P,t), collect the linear extensions of P according to their numbers of descents.',des:'Count positions where the next label is smaller than the current one.'});
contexts['stanley-04']={...contexts['stanley-04'],χ:'When applied to the space in the face-sum identity, this denotes its Euler characteristic.'};
contexts['stanley-15'].H='With a group-element subscript this is a Hecke algebra basis element. The underline distinguishes the Kazhdan–Lusztig basis.';
const variables={'π':'The number pi, about 3.14159.',cosh:'The hyperbolic cosine: $\\cosh x=(e^x+e^{-x})/2$, a curve shaped like a hanging chain.'.replace(/\$|\\/g,''),sinh:'The hyperbolic sine, the average of e to the x and minus e to the −x.',log:'The logarithm: the power to which e must be raised to give the input.',ln:'The natural logarithm: the power to which e must be raised to give the input.',exp:'The exponential function: e raised to the input.',max:'The largest of the listed values.',min:'The smallest of the listed values.',gcd:'The greatest common divisor: the largest whole number dividing all the inputs.',det:'The determinant of a square matrix.',mod:'Compare remainders: two numbers agree when their difference is a multiple of the modulus.',lim:'The value that the expression approaches.',sup:'The least upper bound: the smallest number that no value exceeds.',inf:'The greatest lower bound: the largest number that no value goes below.',dim:'The dimension: how many independent directions there are.',rank:'The rank of a matrix: how many of its rows are independent.',i:'An index picking a position or term.',j:'An index often used alongside i to distinguish a second position.',n:size,k:'An integer parameter or running index. Check its range in this expression.',x:'A variable. When it occurs in a generating function its exponent records the size or statistic being counted.'};
const types='mi,mo,mn,mtext,ms';
const label=n=>n?.localName;
const children=n=>Array.from(n?.children||[]).filter(c=>!['annotation','annotation-xml','mspace','mphantom'].includes(label(c)));
// KaTeX stores alphabet variants as attributes. MathML from arXiv often
// uses the equivalent Unicode character directly. Preserve both conventions.
function token(n){
 const v=clean(n.textContent),variant=n.getAttribute('mathvariant');
 if(!/^[A-Z]$/.test(v))return v;
 const alphabets={'double-struck':'𝔸𝔹ℂ𝔻𝔼𝔽𝔾ℍ𝕀𝕁𝕂𝕃𝕄ℕ𝕆ℙℚℝ𝕊𝕋𝕌𝕍𝕎𝕏𝕐ℤ',script:'𝒜ℬ𝒞𝒟ℰℱ𝒢ℋℐ𝒥𝒦ℒℳ𝒩𝒪𝒫𝒬ℛ𝒮𝒯𝒰𝒱𝒲𝒳𝒴𝒵',fraktur:'𝔄𝔅ℭ𝔇𝔈𝔉𝔊ℌℑ𝔍𝔎𝔏𝔐𝔑𝔒𝔓𝔔ℜ𝔖𝔗𝔘𝔙𝔚𝔛𝔜ℨ'};
 return alphabets[variant]?[...alphabets[variant]][v.charCodeAt(0)-65]:v;
}
function plain(node){
 if(!node)return '';
 if(node.matches(types))return token(node);
 return children(node).map(plain).join('');
}
function voice(node,words=true){
 const c=children(node),tag=label(node);
 if(!c.length){
  const t=token(node);
  if(!words)return t;
  return t===':='?'is defined as':t==='=:'?'defines':ops[t]?.[0]||nameOf(t);
 }
 const v=c.map(a=>voice(a,words)),[a,b,d]=v;
 const join=()=>clean(v.join(words?' ':'')).replace(/\s+([,;.)\]}])/g,'$1');
 const big=['∑','∏','∫','⋃','⋂','lim','max','min'].includes(plain(c[0]));
 switch(tag){
 case 'mfrac':
  if(node.getAttribute('linethickness')?.match(/^0(?:px|em|pt)?$/))return words?a+' choose '+b:'C('+a+','+b+')';
  return words?'('+a+') divided by ('+b+')':'('+a+')/('+b+')';
 case 'msqrt':return '√('+join()+')';
 case 'mroot':return b+'th root of ('+a+')';
 case 'msub':case 'munder':if(words&&b==='minus')return a+' sub minus';return big?a+' over '+b:a+(words?' with index ':'_')+b;
 case 'msubsup':case 'munderover':return big?a+' from '+b+' to '+d:a+'_'+b+'^('+d+')';
 case 'msup':
  if(words&&plain(c[0])==='χ'&&location.pathname.endsWith('opac-038.html'))return 'character in row '+b;
  return a+(!words?'^('+b+')':b==='2'?' squared':b==='3'?' cubed':b==='prime mark'?' prime':/^[0-9−+-]+$/.test(plain(c[1]))||/^[0-9a-z]+$/.test(plain(c[0]))?' raised to ('+b+')':' with superscript '+b);
 case 'mover':return a+' with '+b+' above';
 case 'mtable':return v.join(' · ');
 case 'mtr':return v.join(' ');
 }
 if(words){
  return clean(v.map((s,i)=>{
   const t=plain(c[i]);
   if(['(',')','{','}','[',']',',',';'].includes(t)&&c[i].matches(types))return t;
   if(t===':'&&plain(c[i+1])==='=')return 'is defined as';
   if(t==='='&&plain(c[i-1])===':')return '';
   if(t==='='&&plain(c[i+1])===':')return 'defines';
   if(t===':'&&plain(c[i-1])==='=')return '';
   if(t==='−'&&(!i||/^[=(,+]$/.test(plain(c[i-1]))))return 'negative';
   if(i&&/^(mi|mn|msub|msup|mfrac)$/.test(label(c[i]))&&/^(mn|msup|mfrac)$/.test(label(c[i-1]))&&!/^[,;]$/.test(t))return 'times '+s;
   if(i&&['msubsup','munderover','munder','msub'].includes(label(c[i-1]))&&/^[∑∏∫]/.test(plain(c[i-1])))return 'of '+s;
   return s;
  }).join(' ')).replace(/\s+([,;.)\]}])/g,'$1').replace(/([({\[])\s+/g,'$1');
 }
 return join();
}
function expression(el){
 const ns='http://www.w3.org/1998/Math/MathML';
 const root=document.createElementNS(ns,'math');
 const row=document.createElementNS(ns,'mrow');root.append(row);
 const tr=el.closest('math')?null:el.closest('tr.ltx_eqn_row');
 const sources=[];
 let focus;
 for(const part of tr?tr.querySelectorAll('[data-tex],.inline-math:not([data-tex]),.display-math:not([data-tex])'):[el]){
  if(tr&&(part.closest('tr.ltx_eqn_row')!==tr||part.closest('math,.ltx_eqn_eqno')))continue;
  let m=part.querySelector('math');
  if(!m&&part.dataset.tex){
   const tmp=document.createElement('div');
   try{katex.render(part.dataset.tex,tmp,{displayMode:part.classList.contains('display-math'),strict:false,trust:false,maxSize:30});m=tmp.querySelector('math')}catch{}
  }
  if(!m)continue;
  const block=document.createElementNS(ns,'mrow');
  for(const n of children(m.querySelector('semantics')||m))block.append(n.cloneNode(true));
  if(part===el)focus=block;
  row.append(block);sources.push({part,block,m});
 }
 for(const e of row.querySelectorAll('annotation,annotation-xml,mphantom'))e.remove();
 // Upright letters that stand side by side, such as per or maj, are one word.
 for(const e of [...row.querySelectorAll('mi[mathvariant="normal"]')]){
  if(!e.parentNode||!/^[A-Za-z]$/.test(clean(e.textContent)))continue;
  for(let n=e.nextElementSibling;n&&n.matches('mi[mathvariant="normal"]')&&/^[A-Za-z]$/.test(clean(n.textContent));n=e.nextElementSibling){e.textContent+=clean(n.textContent);n.remove()}
 }
 for(const e of row.querySelectorAll('[id],[data-r],[tabindex],[href]')){
  for(const attr of ['id','data-r','tabindex','href'])e.removeAttribute(attr);
 }
 return {root,row,focus,sources};
}
const cache=new Map(),gaps=[];
function glyph(tex){
 if(!cache.has(tex)){
  const div=document.createElement('div');
  try{katex.render(tex,div,{output:'mathml',strict:false,trust:false});cache.set(tex,normal(plain(div.querySelector('math'))))}catch{cache.set(tex,normal(tex))}
 }
 return cache.get(tex);
}
function prose(node){
 if(!node)return '';
 if(node.nodeType===3)return node.nodeValue;
 if(node.matches?.('math,.katex,[data-tex]')){
  const m=node.matches('math')?node:node.querySelector('math');
  return ' '+(m?voice(m,false):short(node.dataset.tex||'',65))+' ';
 }
 if(node.matches?.('annotation,svg,script,.ltx_tag_equation'))return '';
 return [...node.childNodes].map(prose).join('');
}
function nearby(el){
 const group=el.closest('p,.ltx_para,.ltx_theorem,li,section')||el.parentElement;
 const table=el.closest('table');
 const block=table?.closest('.ltx_para')||group;
 const around=[block.previousElementSibling,block,block.nextElementSibling].filter(a=>a&&a.textContent.length<6500);
 const sentences=around.flatMap(a=>clean(prose(a)).split(/(?<=[.!?])\s+(?=[A-Z])/));
 const statement=el.closest('.ltx_theorem,.ltx_proof,.proof,.thm,.lemma,.definition');
 const title=statement?.querySelector('.ltx_title,b,strong,h4')||el.closest('section')?.querySelector('h2,h3,h4');
 const section=short(clean(prose(title)),110);
 const context=block.textContent.length<10000?clean(prose(block)):'';
 return {section,context,sentences};
}
function meaningIn(s,local){
 if(!s||s.length>22||!/^(\p{L}|[ℤℝ])/u.test(s))return '';
 const safe=s.replace(/[.*+?^$()|[\]\\]/g,'\\$&');
 const re=new RegExp('(?:^|[^\\p{L}\\d_])'+safe+'\\s+(?:denotes?|stands for|represents?|counts?|is (?:the|a|an)|be (?:the|a|an))\\s+[^.;]{3,145}','u');
 for(const sentence of local.sentences){
  const m=sentence.match(re);
  if(m)return 'The nearby text introduces it here. “'+short(sentence.slice(Math.max(0,m.index-14)),180)+'”';
 }
 return '';
}
// Use explicit definitions in the source. Restrict a local convention to its section.
let introductionIndex;
function findIntroduction(el,key){
 if(!introductionIndex){
  introductionIndex=new Map();
  for(const m of document.querySelectorAll('#paper :is(.fw-target,[data-tex])')){
   let anchor=m;
   while(!anchor.previousSibling&&anchor.parentElement?.matches('span:not([data-r]),i,b,em'))anchor=anchor.parentElement;
   const before=clean(anchor.previousSibling?.nodeType===3?anchor.previousSibling.nodeValue:'');
   const after=clean(anchor.nextSibling?.nodeType===3?anchor.nextSibling.nodeValue:'');
   if(!/^(?:denotes?|counts?|represents?|stands for|is (?:the|an?) |be (?:the|an?) )/i.test(after))continue;
   const text=clean(after.split(/[.;]/)[0]);
   if(text.length<11||text.length>175||/(?:the|of|to|on|by|for|and|with|a|an|in|from)$/i.test(' '+text.split(' ').at(-1)))continue;
   if(!/^(?:denotes?|counts?|represents?|stands for)/i.test(text)&&!/(?:let|where|write|here|if|define|take|suppose|assume)$/i.test(before))continue;
   const tex=m.dataset.tex||m.querySelector('annotation')?.textContent;
   if(!tex||tex.length>44)continue;
   const symbol=glyph(tex);
   if(!introductionIndex.has(symbol))introductionIndex.set(symbol,[]);
   introductionIndex.get(symbol).push({m,text});
  }
 }
 const entries=introductionIndex.get(key)||[];
 const prev=entries.filter(a=>a.m===el||(a.m.compareDocumentPosition(el)&Node.DOCUMENT_POSITION_FOLLOWING));
 const found=prev.filter(a=>a.m.closest('section')===el.closest('section')).at(-1)|| (entries.length===1?prev[0]:null);
 if(found)return 'The paper introduces this symbol with the words “'+found.text+'”.';
 return '';
}
function operands(row){
 const parts=[];
 function unpack(n){
  if(['mrow','mstyle','semantics'].includes(label(n))&&
    (children(n).length===1||/[=≡≔≥≤<>⇔⇒≈∈⊂⊆]/.test(n.textContent))){
   for(const c of children(n))unpack(c);
  }else parts.push(n);
 }
 for(const n of children(row))unpack(n);
 return parts;
}
function describeRelation(row){
 // Split at a top-level relation, preserving fractions, bounds and indices.
 const nodes=operands(row);
 let depth=0;
 const relations=[];
 for(const [i,node] of nodes.entries()){
  if(!node.matches('mo'))continue;
  const t=plain(node);
  if(['(','[','{','⟨'].includes(t))depth++;
  if([')',']','}','⟩'].includes(t))depth--;
  if(depth===0&&['=','≔','≥','≤','<','>','∈','≠','⊆','⊂','⇒','⇔','≈','≡','∉'].includes(t))relations.push(i);
 }
 if(!relations.length)return {};
 const i=relations[0],op=plain(nodes[i]),part=arr=>short(arr.map(n=>voice(n,false)).join('').replace(/[:,.;]+$/,''),75);
 const left=part(nodes.slice(0,i)),right=part(nodes.slice(i+1,relations[1]));
 if(!left||!right)return {};
 const names={'=':'gives the same value as','≔':'is defined to mean','≥':'is no smaller than','≤':'cannot exceed','<':'must be strictly below','>':'must be strictly above','∈':'is a member of','∉':'is excluded from','⊆':'is contained in','⊂':'is a subset of','⇒':'is enough to establish','⇔':'holds exactly when','≠':'cannot equal','≈':'is approximately','≡':'is equivalent to'};
 const statement=left+' '+names[op]+' '+right+'.';
 const computation=right.includes('∑')?'The sum collects the separate contributions. Identify which choices its index runs over.':right.includes('∏')?'The product combines one factor per allowed choice.':'';
 if(relations.length>1){
  const end=part(nodes.slice(relations.at(-1)+1));
  if(end&&relations.every(j=>plain(nodes[j])==='='))return {statement:'The chain rewrites '+left+' as '+end+'. Each intermediate expression has the same value.',role:'The last form can replace the first one in the next step.'};
  if(end&&relations.length===2&&['≤','<'].includes(op)&&['≤','<'].includes(plain(nodes[relations[1]])))return {statement:right+' is between '+left+' and '+end+'. A strict sign excludes that endpoint.',role:'Both a lower and an upper bound are being imposed on '+right+'.'};
 }
 return {statement,role:computation||({
  '≥':'This gives a lower bound for '+left+'. Any smaller candidate is ruled out.',
  '≤':'This gives an upper bound for '+left+'. Any larger candidate is ruled out.',
  '∈':'The argument can use the defining properties of '+right+' for '+left+'.',
  '⊆':'To prove this inclusion, start with an arbitrary member of '+left+' and show it belongs to '+right+'.',
  '⇒':'Once '+left+' is known, the proof can use '+right+'.',
  '=':'The two forms can be substituted for one another under the stated conditions.'
 })[op]};
}

function makeSteps(row,x,P,local,el){
 const id=location.pathname.split('/').pop().replace(/b?\.html$/,''),notation=contexts[id]||{};
 const exact=new Map(),steps=[],groups=new Map();
 for(const [tex,description] of [...(P.glossary||[]),...(x.sym||[])]){
  if(typeof tex!=='string'||!description)continue;
  const key=glyph(tex);
  if(key&&!P.study)exact.set(key,description);
 }
 for(const [tex,description] of (P.scope||(r=>r))([...(P.letters||[]),...(P.symbols||[])],el))exact.set(glyph(tex),description);
 const whole=normal(plain(row));
 function add(key,head,text,node,rich=false){
  if(groups.has(key)){groups.get(key).nodes.push(node);return}
  const step={head,text,nodes:[node],rich};
  groups.set(key,step);steps.push(step);
 }
 function visit(node){
  const t=label(node),parts=children(node);
  if(node.matches(types)){
   const v=token(node);
   if(!v)return;
   const key=normal(v),parent=node.parentElement,base=plain(parent.firstElementChild);
   const index=['msub','msubsup','munder','munderover'].includes(label(parent))&&node!==parent.firstElementChild;
   const bound=node.closest('munderover,munder,msubsup,msub');
   const variable=bound&&/^[∑∏∫]/.test(plain(bound))&&plain(children(bound)[1]).split(/[=≤≥∈]/)[0]===v;
   const op=ops[v];
   const head=index&&v==='−'&&base==='N'?'Negative entries':op?op[0]:t==='mn'?'Number '+v:t==='mtext'?'Words in the formula':nameOf(v);
   let detail=exact.get(key),rich=!!detail;
   if(index&&v==='−'&&id==='opac-038'&&whole.startsWith('N-(λ)'))rich=false;
   if(!detail&&t==='mi'&&!op)detail=findIntroduction(el,key)||meaningIn(v,local);
   if(!detail)detail=op?.[1]||notation[v]||notation[key]||notation[v.normalize('NFKC')];
   if(variable)detail='This is the running index. Replace '+v+' by each allowed value in the following term.';
   if(t==='mn')detail=label(parent)==='msup'&&node!==parent.firstElementChild?'The exponent '+v+' applies to '+(base===')'?'the entire preceding value':base)+'.':index?'This selects the entry labelled '+v+'.':'The fixed value '+v+'. '+(v==='0'?'In a comparison it separates positive from negative values.':v==='1'?'Multiplying by one leaves a value unchanged.':'');
   if(t==='mtext'&&!detail)detail='“'+v+'” is part of the author’s wording. Read it alongside the expressions on either side.';
   if(id==='opac-038'&&whole.startsWith('N-(λ)')&&index&&v==='−')detail='This minus is a label for the negative entries. It does not tell you to subtract.';
   if(!detail&&index)detail='This subscript selects a member of the family labelled '+base+'.';
   if(!detail&&node.nextElementSibling&&plain(node.nextElementSibling)==='(')detail='Here '+v+' names a function or operation. Read the following parentheses as its input.';
   if(!detail&&node.nextElementSibling&&plain(node.nextElementSibling)==='∈')detail='This is a member of the set written after ∈. The set determines which values are allowed.';
   if(!detail&&['msub','msubsup'].includes(label(parent))&&node===parent.firstElementChild)
    detail='This names a family of objects. The index '+short(voice(children(parent)[1],false),45)+' selects the member used here. The author’s description is under In this paper.';
   if(!detail&&node.nextElementSibling&&['=','≔',':='].includes(plain(node.nextElementSibling)))
    detail='This is the quantity being specified. Follow the expression after the sign to see how it is calculated.';
   if(!detail)detail=variables[v];
   // A letter that nobody has explained gets no step of its own. The checker lists it as a gap to fill.
   if(!detail){if(v==='~'||!/[\p{Lu}\p{Ll}\p{Lo}\p{Sm}\p{So}]/u.test(v))return;gaps.push(v);if(nameOf(v)!==v)detail='The Greek letter '+nameOf(v)+', used here as a name.';else return}
   add('atom'+t+v+(variable?'bound':index?'sub':''),head,detail,node,rich);return;
  }
  for(const child of parts)visit(child);
  if(!parts.length)return;
  const val=plain(node),key=normal(val),[a,b,c]=parts.map(p=>short(voice(p,false),50));
  if(!key)return;
  let head,detail;
  if(exact.has(key)&&node!==row){add('term'+key,'In this paper',exact.get(key),node,true);return}
  if(t==='mfrac'){
   const choose=node.getAttribute('linethickness')?.match(/^0(?:px|em|pt)?$/);
   head=choose?'Binomial coefficient':'Fraction';
   detail=choose?'Choose '+b+' objects from '+a+' without regard to order.':'Divide the entire numerator, '+a+', by the denominator, '+b+'. The denominator must be nonzero.';
  }else if(t==='msqrt'||t==='mroot'){
   head='Root';detail=t==='msqrt'?'For a nonnegative input, take the nonnegative number whose square is the input.':'The root index tells you which power reverses this operation.';
  }else if(/^(msub|msup|munder|mover|msubsup|munderover)$/.test(t)){
   if(['∑','∏','⋃','⋂','∫','lim','min','max'].includes(a)){
    head='Range of '+a;detail='Use '+b+(c?' as the starting condition and continue through '+c:' to determine which values are allowed')+'. '+(ops[a]?.[1]||'');
   }else if(t==='msup'){
    head='Superscript';detail=a==='χ'&&id==='opac-038'?'The raised label selects the character-table row. It is not a power.':a===')'?'The exponent '+b+' applies to the entire value ending at this parenthesis.':b==='2'?'Square '+a+' by multiplying it by itself.':b==='−1'?'For a number, take the reciprocal. For a map or group element, take its inverse.':b==='′'?'The prime marks a related object. For a partition, swap rows and columns.':'The raised '+b+' applies to '+a+'. It can mark a power or label a particular object. Check the paper’s notation.';
   }else if(t==='msub'||t==='msubsup'){
    head='Subscript';detail=a==='N'&&b==='−'&&id==='opac-038'?'N with a minus label counts negative entries.':'Read '+a+' with index '+b+'. The lowered part identifies which member of the family is meant.'+(c?' The raised '+c+' applies to this indexed object.':'');
   }else{head='Modified symbol';detail='The mark '+b+' distinguishes this version of '+a+' from the unmarked one.'}
  }else if(t==='mtable'){
   head='Read across the rows';detail='There are '+parts.length+' rows. Read each row left to right, then compare the corresponding positions down the columns.';
  }
  if(head)add(t+key,head,detail,node);
 }
 visit(row);
 const special=readings.find(([slug,re])=>slug.split(' ').includes(id)&&re.test(whole.normalize('NFKC')));
 const read=voice(row),sign=whole.match(/(⇔|⇒|≥|≤|≠|=|<|>|∈|⊆)/);
 const relation=describeRelation(row);
 const interpretation=special?.[2]||exact.get(whole)||relation.statement||'';
 const why=special?.[3]||(!P.study&&x.why)||'';
 const role=local.section||'This passage';
 const purpose=relation.role||(/define|denote|write |let |put |set |defined/i.test(local.context)?'The surrounding text introduces notation or assumptions. The following argument can now refer to these objects by their shorter names.':
 /hence|therefore|thus|follows|implies|consequently/i.test(local.context)?'This step draws a consequence from the preceding conditions. Compare the quantities that have changed with the ones that stayed fixed.':
 /bound|inequal|at most|at least/i.test(local.context)||/[≥≤<>]/.test(whole)?'This comparison restricts the possible values. The direction of the inequality determines which side supplies the bound.':
 /proof/i.test(role)?'This expression is used in the proof. Read the preceding assumption and the following conclusion together to see the step it supports.':
 /theorem|lemma|proposition|claim|corollary/i.test(role)?'This is part of the claim being established. Check which restrictions are hypotheses and which conclusion they imply.':'Read the expression together with the author’s surrounding explanation.');
 const selectedText=normal(voice(row,false));
 const related=local.context.split(/(?<=[.!?])\s+(?=[A-Z])/).find(s=>normal(s).includes(selectedText));
 const quote=related&&related.length>selectedText.length+14?related:
  local.sentences.find(s=>s.length>20&&/\b(?:prove|define|show|implies|hence|because|since|where|denote|obtain|follows|count|given|result)\b/i.test(s))||local.context||local.sentences[0]||'';
 return {steps,read,interpretation,sign,why,role,purpose,quote,rich:!special&&exact.has(whole),whyRich:!special&&!P.study,whole};
}
// Use the paper's rendered glyphs for display. MathML supplies the teaching
// steps, but its browser layout can differ from the visible KaTeX formula.
function formulaView(sources,steps,eq){
 const strip=document.createElement('div');
 strip.className='fw-strip';
 const marked=new Map(),sizes=[];
 const key=s=>normal(s).normalize('NFKC').replace(/[\u200b-\u200f\u2060-\u2064]/g,'');
 for(const {part,block,m} of sources){
  const original=m.closest('.katex')||m;
  const copy=original.cloneNode(true);
  copy.classList.remove('fw-target','sel','hov','r');
  for(const n of [copy,...copy.querySelectorAll('[id],[data-r],[tabindex],[href]')]){
   for(const a of ['id','data-r','data-kind','tabindex','href'])n.removeAttribute(a);
  }
  const box=document.createElement('span');
  box.className='fw-part';
  if(original.closest('.katex-display'))box.classList.add('katex-display');
  box.append(copy);strip.append(box);
  sizes.push({original,copy,part});
  // A native MathML table can contain smaller, separately typeset expressions.
  const nested=copy.querySelectorAll('.katex');
  original.querySelectorAll('.katex').forEach((child,i)=>sizes.push({original:child,copy:nested[i],part}));
  const visual=copy.matches('.katex')&&copy.querySelector('.katex-html');
  const atoms=[...block.querySelectorAll(types)].filter(n=>clean(n.textContent));
  if(!visual){
   const displayed=[...copy.querySelectorAll(types)].filter(n=>clean(n.textContent)&&!n.closest('mphantom,annotation-xml'));
   atoms.forEach((a,i)=>marked.set(a,[displayed[i]||copy]));
   continue;
  }
  // KaTeX can render the denominator before the numerator in DOM order.
  // Match occurrences by glyph within each formula cell, not by DOM index.
  const glyphs=new Map(),used=new Map();
  function index(value,node){
   if(!value)return;
   if(!glyphs.has(value))glyphs.set(value,[]);
   glyphs.get(value).push(node);
  }
  for(const n of visual.querySelectorAll('span')){
   if(n.childElementCount)continue;
   const value=key(n.textContent);
   if(!value)continue;
   index(value,n);
   if([...value].length>1)for(const letter of new Set(value))index(letter,n);
  }
  for(const atom of atoms){
   const value=key(atom.textContent);
   const matches=glyphs.get(value)||glyphs.get(key(token(atom)));
   if(matches){
    const i=used.get(value)||0;
    marked.set(atom,[matches[i%matches.length]]);used.set(value,i+1);
   }else{
    const pieces=[...value].map(v=>glyphs.get(v)?.[0]).filter(Boolean);
    if(pieces.length)marked.set(atom,pieces);
   }
  }
  for(const atom of atoms){
   if(marked.has(atom))continue;
   const radical=atom.closest('msqrt,mroot')&&visual.querySelector('.sqrt');
   const delim=visual.querySelector(atom.textContent==='}'?'.mclose':'.mopen');
   marked.set(atom,[radical||delim||visual]);
  }
 }
 eq.append(strip);
 for(const step of steps){
  const active=new Set();
  for(const node of step.nodes){
   const tokens=node.matches(types)?[node]:node.querySelectorAll(types);
   for(const atom of tokens)for(const glyph of marked.get(atom)||[])active.add(glyph);
  }
  step.display=active.size?[...active]:[strip];
 }
 // Overlay scrollbars disappear on touch devices, so supply a persistent
 // draggable control there. Platforms with native tracks use those instead.
 const bar=document.createElement('input');
 bar.type='range';bar.className='fw-pan';bar.min=0;bar.step=1;bar.value=0;bar.hidden=true;
 bar.setAttribute('aria-label','Scroll formula horizontally');
 eq.after(bar);
 eq.tabIndex=0;eq.setAttribute('role','region');eq.setAttribute('aria-label','Selected formula');
 const sync=()=>{bar.value=String(eq.scrollLeft)};
 eq.addEventListener('scroll',sync,{passive:true});
 bar.oninput=()=>{eq.scrollLeft=Number(bar.value)};
 function measure(){
  if(!eq.isConnected)return;
  for(const {original,copy,part} of sizes){
   const style=getComputedStyle(original.isConnected?original:part);
   copy.style.fontSize=style.fontSize;
   copy.style.color=style.color;
  }
  const limit=eq.scrollWidth-eq.clientWidth;
  bar.max=String(limit);
  bar.hidden=limit<=1||eq.offsetHeight-eq.clientHeight>3;
  sync();
 }
 function reveal(targets){
  if(!targets?.length){eq.scrollLeft=0;return}
  const b=eq.getBoundingClientRect(),r=targets[0].getBoundingClientRect();
  if(r.left<b.left+4||r.right>b.right-4)eq.scrollLeft+=r.left-b.left+Math.min(r.width,b.width)/2-b.width/2;
  sync();
 }
 measure();
 if(document.fonts)document.fonts.ready.then(measure);
 if(window.ResizeObserver){
  const observer=new ResizeObserver(()=>{
   if(!eq.isConnected){observer.disconnect();return}
   measure();
  });
  observer.observe(eq);observer.observe(strip);
 }
 return reveal;
}
function mount(el,panel,x,P,math){
 const {root,row,focus,sources}=expression(el);
 if(!row.textContent)return;
 const local=nearby(el);
 const {steps,read,interpretation,sign,why,role,purpose,quote,rich,whyRich}=makeSteps(row,x,P,local,el);
 if(!steps.length)return;
 const ui=document.createElement('section');
 ui.className='fw';ui.setAttribute('aria-label','Formula walkthrough');
 ui.innerHTML='<div class="fw-top"><strong>Read the formula</strong><span></span></div>'+
 '<div class="fw-equation"></div><div class="fw-tabs"><button>Symbols</button><button>Whole formula</button><button>In this proof</button></div>'+
 '<div class="fw-controls"><button aria-label="Previous formula step">‹</button><select aria-label="Formula step"></select><button aria-label="Next formula step">›</button></div>'+
 '<div class="fw-info" aria-live="polite"></div>';
 const find=s=>ui.querySelector(s),tabs=[...ui.querySelectorAll('.fw-tabs button')];
 const info=find('.fw-info'),counter=find('.fw-top span'),select=find('select'),eq=find('.fw-equation');
 const [back,next]=ui.querySelectorAll('.fw-controls button');
 const append=(tag,str,asMath=false)=>{
  const n=document.createElement(tag);
  if(asMath){n.innerHTML=str;math(n)}else n.textContent=str;
  info.append(n);
 };
 const total=steps.length;
 for(const [j,step] of steps.entries()){
  const v=short(voice(step.nodes[0],false),22);
  select.add(new Option((j+1)+'. '+v+(v===step.head?'':'  ·  '+step.head),j));
 }
 select.add(new Option('Whole formula',total));
 select.add(new Option('Role in the paper',total+1));
 tabs[2].textContent='In this paper';
 panel.querySelector('.p-top').after(ui);
 const reveal=formulaView(sources,steps,eq);
 let current=-1,last=0;
 function go(i){
  i=Math.min(total+1,Math.max(0,i));
  if(current===i)return;
  if(current>=0&&current<total)for(const n of steps[current].display)n.classList.remove('fw-lit');
  current=i;select.value=String(i);back.disabled=i===0;next.disabled=i===total+1;
  tabs.forEach((tab,j)=>tab.setAttribute('aria-pressed',j===(i<total?0:i-total+1)));
  counter.textContent=i<total?(i+1)+' of '+total:i===total?'Putting it together':'The argument';
  info.replaceChildren();
  if(i<total){
   last=i;
   const step=steps[i];
   for(const n of step.display)n.classList.add('fw-lit');
   const title=document.createElement('h3'),mini=root.cloneNode(false);
   const atom=step.nodes[0].cloneNode(true);
   atom.classList.remove('fw-lit');
   mini.append(atom);title.append(mini,document.createTextNode(step.head===plain(atom)?'What it represents':step.head));info.append(title);
   append('div',step.text,step.rich);
  }else if(i===total){
   append('h3','Read it aloud');
   append('p',read);
   if(interpretation)append('div',interpretation,rich);
   else if(sign)append('div',ops[sign[0]]?.[1]||purpose);
   else if(steps.length===1)append('div',steps[0].text,steps[0].rich);
   else if(!P.study&&x.head)append('div','Used here for this point: '+x.head+'.',true);
   else append('div',purpose);
  }else{
   append('h3',role);
   append('div',why||purpose,!!why&&whyRich);
   if(quote)append('blockquote',short(quote,450));
   if(P.study&&x.say)append('p',x.say,true);
  }
  reveal(steps[i]?.display);
 }
 const lookup=new WeakMap();
 steps.forEach((s,i)=>s.display.forEach(n=>{if(!lookup.has(n))lookup.set(n,i)}));
 eq.addEventListener('click',e=>{
  for(let n=e.target;n&&n!==eq;n=n.parentElement)if(lookup.has(n)){go(lookup.get(n));break}
 });
 back.onclick=()=>go(current-1);next.onclick=()=>go(current+1);
 tabs[0].onclick=()=>go(last);tabs[1].onclick=()=>go(total);tabs[2].onclick=()=>go(total+1);
 select.onchange=()=>go(Number(select.value));
 ui.onkeydown=e=>{
  if(e.target===select||e.target===eq||e.target.matches('.fw-pan')){e.stopPropagation();return}
  if(['ArrowRight','ArrowLeft'].includes(e.key)){e.preventDefault();e.stopPropagation();go(current+(e.key==='ArrowRight'?1:-1))}
 };
 const first=focus&&steps.findIndex(s=>s.nodes.some(n=>focus.contains(n)));
 go(first>0?first:0);

}
window.formulaGuide={
 gaps,
 // Every symbol without an explanation, with the number of formulas that use it.
 survey(P){const out={};for(const el of document.querySelectorAll('#paper .fw-target,#paper [data-tex]')){const x=P.x[el.dataset.r];if(!x)continue;gaps.length=0;const {row}=expression(el);if(!row.textContent)continue;makeSteps(row,x,P,nearby(el),el);for(const v of new Set(gaps))out[v]=(out[v]||0)+1}return out},
 prepare(P){
  if(document.querySelector('#transcript'))return;
  let j=0;
  for(const atom of document.querySelectorAll('#paper .katex')){
   const r=atom.closest('[data-r]'),x=P.x[r?.dataset.r];
   if(!x||atom.closest('a')||atom.parentElement.closest('.katex'))continue;
   const key='expression-'+(++j);
   P.x[key]={...x,kind:'Formula'};
   atom.dataset.r=key;atom.classList.add('fw-target');
  }
 },
 is:el=>!!el?.matches('.fw-target,.inline-math,.display-math,[data-tex]'),
 mount
};
})();
