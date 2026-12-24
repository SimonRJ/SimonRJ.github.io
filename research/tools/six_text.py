"""Editorial content for Simon's Six. Source links describe precedents, not endorsements."""
import re
import long_films
records=[
dict(slug='signs',title='Character sign independence',topic='Representation theory',
question='Do four signs in a character table eventually behave like four independent coin flips?',
intro='A character table records how the symmetries of a set act in different representations. Each row describes one representation. Each column groups permutations with the same cycle lengths. Keep just the plus and minus signs.',
tryit='Pick two rows and two columns in the table for four objects. The coloured corners give your rectangle. Try including the zeros and watch which rectangles get skipped.',
variants=['Nonzero rectangles','Include skipped rectangles'],label='Character table of S₄',
before=r'Fix integers \(r,s\geq1\). In the ordinary irreducible character table of \(S_n\), sample an ordered list of \(r\) distinct rows uniformly. Independently sample an ordered list of \(s\) distinct columns uniformly, weighting each conjugacy class equally. Let \(X\) be the resulting submatrix and \(E\) the event that it contains no zero. For every \(\varepsilon\in\{-1,+1\}^{r\times s}\),',
formula=r'\lim_{n\to\infty}\Pr\!\left(\operatorname{sgn}X=\varepsilon\mid E\right)=2^{-rs}.',
after='The sign is taken entry by entry. A fixed 2 × 2 pattern would occur in 1 out of 16 eligible samples in the limit. This leaves room for individual rows with unusually many negative entries.',
evidence='Exact rectangle counts',introdata='The Murnaghan–Nakayama rule gives the full character tables. Counting the four joint column types for each row pair accounts for 212,424,005,996,468 eligible ordered rectangles at n = 30. The example above uses increasing indices to avoid repeated displays. The test includes both orders.',
table=[['n','Rarest pattern','Most frequent'],[10,'3.969%','10.813%'],[20,'5.615%','7.402%'],[30,'6.042%','6.563%']],
attack='Aim first for cancellation in the product of the four corner signs. If the nonzero fraction stays bounded away from zero, two applications of Cauchy–Schwarz reduce the full prediction to that single average. The research notes give the reduction. The density assumption still needs justification.',
scope='A proposed extension of Miller’s sign conjecture. His one-entry prediction is exactly the 1 × 1 case. The additional claim concerns all patterns, including signs that share a row or column.',
terms='character ratios, conditional positivity, joint sign patterns, signed submatrices, quasirandomness, spectral norm and zero density',
refs=[
('A. R. Miller · Question 3','1306.1219','Asks whether the positive and negative counts have limiting ratio one.'),
('A. R. Miller · Conjecture 3','1708.03267','Explicitly predicts a fair sign conditional on a nonzero entry.'),
('Peluse & Soundararajan · Zeros in the character table','2603.28510','Studies mechanisms producing zeros. The rectangle question conditions on avoiding them.'),
('Hopkins · OPAC-038','https://realopacblog.wordpress.com/2025/05/02/maximizing-negative-entries-in-symmetric-group-character-tables/','Asks about a maximising row, a different statistic from a uniformly sampled rectangle.')],
related=('/problems/opac-038.html','OPAC-038 · Negative entries'),files=['part_sign_test']),
dict(slug='trees',title='Single-cut tree reconstruction',topic='Graph theory',
question='If you only know how often each collection of piece sizes occurs, can you recover the tree?',
intro='A tree is a network with exactly one path between any two vertices. Cut some edges, count the vertices in each remaining piece and sort the counts. Forget which vertices went together. Repeat for every choice of the same number of cuts.',
tryit='Switch between trees A and B. With three cuts, sizes 1 + 1 + 2 + 6 occur 21 times in A and 20 in B. Switch to four cuts and compare the entire lists. They now agree even though the trees differ.',
variants=['Tree A · 3 cuts','Tree B · 3 cuts','Tree A · 4 cuts','Tree B · 4 cuts'],label='Two trees on ten vertices',
before=r'For any tree \(T\) on \(n\ge4\) vertices, set \(k=\lfloor n/3\rfloor\). For each \(k\)-element subset of its edges, remove exactly those edges and sort the sizes of the resulting components. Let \(\mathcal D_k(T)\) be the multiset of these lists, retaining every multiplicity. For any two trees of order \(n\),',
formula=r'\mathcal D_k(T_1)=\mathcal D_k(T_2)\quad\Longrightarrow\quad T_1\cong T_2.',
after='Isomorphic trees differ only in the names of their vertices. The input uses one cut size, with no edge labels or data from smaller cuts. The choice of one third is empirical.',
evidence='Finite reconstruction test',introdata='All 9,114,282 unlabelled trees of orders 4 through 22 were tested. For each cut, multiply fixed weights for the sizes of its pieces. Sum over the cuts modulo 2⁶⁴. Identical multisets must give identical sums. Within each order the sums were all distinct. Selected results follow.',
table=[['Vertices','Trees','Repeated sums'],[18,'123,867',0],[20,'823,065',0],[21,'2,144,505',0],[22,'5,623,756',0]],
attack='Try caterpillars, trees whose non-leaf vertices form a path. Can the positions of the attached leaves be recovered up to reversal? For a counterexample it suffices to give two nonisomorphic trees, with matching multiplicities for every partition at the prescribed cut size.',
scope='A proposed explicit choice of cut size in a programme raised by Smith, Smith and Tian. Keeping exactly the power-sum terms of length ⌊n/3⌋ + 1 in the chromatic symmetric function gives the same data, up to a common sign. A proof would imply Stanley’s tree-distinguishing conjecture.',
terms='unlabelled k-cuts, fixed-length partitions, homogeneous layers, chromatic symmetric functions, restricted U-polynomials and reconstruction decks',
refs=[
('Smith, Smith & Tian · Symmetric Chromatic Polynomial of Trees','1505.01889','Page 5 discusses one size of unlabelled cuts. Their labelled reconstruction and successive computational filters use different information.'),
('Aliste-Prieto, de Mier & Zamora · Restricted U-polynomials','2002.08186','For every fixed depth there are indistinguishable trees. Here the depth grows with n.'),
('Heil & Ji · Comparing chromatic symmetric functions','1801.07363','A restriction on the largest component size differs from a restriction on the number of components.'),
('Orellana & Tomba · Proper implies improper','2611.18940','A reduction for the broader Stanley question using weighted trees.')],
related=('/problems/?set=stanley','Browse Stanley problems'),files=['algtree']),
dict(slug='balanced-pairs',title='Disjoint balanced pairs',topic='Order theory',
question='How many separate pairs of tasks can go either way in a random schedule?',
intro='Imagine jobs with prerequisites. A valid schedule respects all of them. Call two jobs balanced if each has at least a one-in-three chance of coming first when every valid schedule is equally likely.',
tryit='Read the diagram from bottom to top. A, B and C must all finish before D, and D precedes E. X can go anywhere. Compare X with A, then select B before C. No task is needed twice.',
variants=['X before A','B before C','A before B','D before X','E before X'],label='Six jobs, 36 schedules',
before=r'Let \(P\) be a finite partially ordered set with \(m\) minimal elements, meaning elements with no predecessors. Choose a linear extension \(L\) uniformly from all total orders respecting \(P\). There exist at least \(\lfloor m/2\rfloor\) pairwise vertex-disjoint pairs \(\{x_i,y_i\}\) of distinct elements of \(P\) such that for every pair',
formula=r'\frac13\leq\Pr(x_i<_L y_i)\leq\frac23.',
after='The pairs may use any elements. All probabilities refer to the original set of schedules. No element may belong to two selected pairs. Reversing the order gives the corresponding statement for maximal elements.',
evidence='Exact schedule counts',introdata='All posets through nine elements passed. The nine-element check used 2,119,104 predecessor-mask representations, with possible repetitions. Dynamic programming counts extensions through each intermediate set of completed jobs. A matching search finds the most disjoint balanced pairs.',
table=[['Minima at n = 9','Predicted minimum','Observed minimum'],[2,1,1],[4,2,2],[6,3,3],[8,4,4],[9,4,4]],
attack='The target is sharp on antichains, where every order is allowed. To see why 1/3 matters, use the six-job example. Every pair involving X has balance at most 1/3. Above that threshold only pairs among A, B and C remain, so two disjoint pairs are impossible. Try proving the general case with four minima first.',
scope='A proposed packing version of the 1/3–2/3 problem. A theorem about one pair does not permit deleting it and starting over, because the distribution of the remaining order can change. Aires and Kahn give a route to a near-bound by grouping minima of comparable expected rank.',
terms='balanced comparisons, matching number, minimal elements, simultaneous comparisons, order polytopes, expected ranks, Kahn–Saks and Gold Partition',
refs=[
('Aires & Kahn · Balancing Extensions in Posets of Large Width','2509.11549','Corollary 8.3 applies to large groups of minima of comparable expected rank. Grouping in dyadic intervals and pairing within them leaves at most O(log n) unmatched minima.'),
('Aires · Proof of the Kahn Saks Conjecture','2609.30895','Large width forces the best comparison towards a half. The proposed bound concerns the number of disjoint comparisons.'),
('Aguilera · A gap above one third','2612.27594','This preprint treats the best individual pair and the equality cases.'),
('Gupta · Balance Constants, Majority Cycles, and the Gold Partition Conjecture','2607.23926','Examines different requirements on fixed comparisons and their joint outcomes.')],
related=('/problems/other-05.html','The 1/3–2/3 problem'),files=['poset']),
dict(slug='hat',title='The Price of Repetition',topic='Combinatorial geometry',
question='Can a fixed handful of gaps make the hat tile repeat on ever larger sheets of wallpaper?',
intro='In 2023, David Smith, Joseph Samuel Myers, Craig S. Kaplan and Chaim Goodman-Strauss showed that the hat can cover the whole plane perfectly, but every perfect tiling is nonperiodic. What happens if we let the wallpaper printer miss a few spots?',
tryit='This board wraps around both ways. Each hat covers eight little kites. The red dots mark empty kites. Turn on Repeat pattern to see tiles cross the edges. Compare the 6 × 6 and 8 × 8 boards. The bigger one needs only half as much empty space.',
variants=['4 × 4 · 11 hats','6 × 6 · 25 hats','8 × 8 · 47 hats','12 × 12 · 106 hats'],label='One repeating board',
before=r'Let \(T_n\) be the regular hexagonal grid with centres identified modulo \(n\) in each of two unit lattice directions at \(60^\circ\). Divide each hexagon into six kites by joining its centre to all side midpoints. A placement is a grid-aligned copy of the eight-kite hat of Smith et al., allowing rotations by multiples of \(60^\circ\) and reflections. Let \(P(n)\) be the maximum number of placements sharing no kites on \(T_n\), and \(D(n)=6n^2-8P(n)\). For the Fibonacci numbers \(F_1=F_2=1\), \(F_{k+2}=F_{k+1}+F_k\), we conjecture',
formula=r'\sup_{k\ge 2} D(4F_k)<\infty.',
after='In other words, one fixed number of empty kites should suffice per repeat on every board of side 4, 8, 12, 20, 32, 52 and so on. The gaps can be scattered. All other kites must belong to whole hats. Even a board with a million times as many cells gets the same allowance.',
evidence='Why the larger board wins',introdata='A gap-free board would repeat to give a periodic tiling of the plane. The hat theorem rules this out. On an even board the number of empty kites is a multiple of eight, so eight is the smallest possible positive answer. The packings at 4 and 8 attain it. At 6 an exhaustive search also ruled out 26 hats. At 12 the example leaves 16 empty kites and a better packing may exist.',
table=[['Side','Kites','Hats shown','Minimum empty'],[4,96,11,8],[6,216,25,16],[8,384,47,8],[12,864,106,'8 or 16']],
attack='Can you fit 107 hats on the 12 × 12 board? For the general problem, try moving the cuts that define a repeat so that they cross fewer disagreements. A proof needs one constant that works at every Fibonacci size. To disprove it, show that the minimum exceeds any given allowance along some subsequence.',
scope='Smith and coauthors settled the problem of a single aperiodic tile. Labbé and Selinger subsequently described perfect hat tilings using a partition on a torus. Their torus records instructions for an infinite tiling. Here the physical board itself wraps around, and we minimise uncovered kites in a packing. The proposed uniform bound goes beyond the sublinear estimate derived here.',
terms='hat monotile, einstein, toroidal packing, kites, vacancies, periodic approximants, almost tilings, bounded defects, seams, Fibonacci periods and Markov partitions',
refs=[
('Smith, Myers, Kaplan & Goodman-Strauss · An aperiodic monotile','2303.10798','The 2023 discovery, published in 2024, rules out a perfect repeating board.'),
('Labbé & Selinger · A construction of the hat tilings by a Markov partition','2604.20964','The 2026 preprint gives the lattice in equation (1) and the tiling construction in Proposition 3.4. These motivate the Fibonacci sizes.'),
('Kaplan · Hat geometry','https://github.com/isohedral/hatviz/blob/main/geometry.js','The boundary coordinates give an independent check of the eight-kite shape.'),
('Mathematics Stack Exchange · Aperiodic tilings on a torus','https://math.stackexchange.com/questions/4695592/can-a-patch-of-an-aperiodic-tiling-of-the-plane-be-mapped-onto-glued-into-a-cl','A 2023 question about fitting a patch on a closed surface while satisfying the tiling rules.'),
('Li & Boyle · The Penrose Tiling is a Quantum Error-Correcting Code','2311.13040','Section V discusses defects on a torus for Penrose matching rules. Here we count uncovered kites in hat packings.'),
('de Wit · The hat polykite as an Iterated Function System','2510.00409','Fibonacci translations occur in a related construction of hat tilings. The proposed bound concerns vacancies on finite boards.'),
('Jagannathan & Duneau · Ammann–Beenker approximants','2308.07701','An example of periodic approximations for a different tiling system.')],
related=('https://cs.uwaterloo.ca/~csk/hat/','Explore the original discovery'),files=['hats','hat_search']),
dict(slug='latin-squares',title='Giant components in Latin squares',topic='Random structures',
question='Why might adding one row and one column split a giant network in two?',
intro='A Latin square uses every symbol once in each row and column. Pick two rows. Match the symbols in the same column. Follow the matches until you return to your starting symbol. If one trip visits all symbols, join those two rows with an edge.',
tryit='The left grid highlights two rows. The right diagram shows every connection, grouping rows by permutation parity. The brackets below show the trips. Gold flashes trace the matches. Change the size from six to seven and see where edges are allowed.',
variants=['6 × 6 · even order','7 × 7 · odd order'],label='From rows to a network',
before=r'Choose a labelled Latin square uniformly among all squares of order \(n\). View its rows as permutations \(\sigma_i\) from columns to symbols. Join \(i,j\) when \(\sigma_j\sigma_i^{-1}\) is an \(n\)-cycle. Let \(C_1\ge C_2\ge C_3\) be the three largest component sizes, padding with zeros. Let \(\rho\) be the positive solution of \(\rho=1-\exp(-e\rho)\), where \(e\) is Euler’s number. As \(n\to\infty\),',
formula=r'\frac{(C_1,C_2,C_3)}{n}\xrightarrow{\mathbb P}\begin{cases}(\rho,0,0)&n\text{ even},\\[3pt](\rho/2,\rho/2,0)&n\text{ odd}.\end{cases}',
after='A component is a group reachable by following edges. The prediction is about typical large squares. The two examples above illustrate the parity rule only. An n-cycle has sign (−1)ⁿ⁻¹. For even n edges cross parity classes. For odd n they stay inside a class. The conjectured giant fractions are about 91.74% or twice 45.87%.',
evidence='Exploratory switching simulation',introdata='The table shows mean component fractions from a walk that switches cycles in Latin squares. There were 1,000 recorded states per order below 160 and 400 at each of 160 and 161. Successive observations are dependent. No mixing bound certifies uniformity.',
table=[['Order','Largest','Second','Third'],[60,'91.78%','2.43%','1.64%'],[61,'51.90%','39.03%','2.91%'],[160,'91.98%','1.22%','0.83%'],[161,'49.79%','41.76%','1.30%']],
attack='Try the distribution of the degree of one row. A Poisson branching process with mean e gives the proposed survival probability. To prove the prediction one must also exclude hidden subdivisions of a parity class. One-edge and two-edge estimates alone leave room for them.',
scope='The graph construction, parity constraint and predicted number of edges all have precedents. The question here concerns the number and relative sizes of the largest connected components under the uniform Latin-square law.',
terms='perfect-pair graph, Hamiltonian row cycles, 1-factorisations, row parity, giant components, random Latin squares and inhomogeneous random graphs',
refs=[
('Behague · Semi-perfect 1-Factorizations of the Hypercube','1811.06389','Earlier graph construction from perfect pairs of matchings and the bipartiteness obstruction.'),
('Gill, Mammoliti & Wanless · Canonical labelling of Latin squares','2402.06205','Section 7 discusses Hamiltonian row cycles, parity and the expected number of pairs.'),
('Kwan, Petrova & Sawhney · Parities in random Latin squares','2509.13125','Approximates the row parity vector by independent fair signs.'),
('Kopfová, Kwan, Montgomery & Petrova · Asymptotic probabilities in random Latin squares','2611.24564','Theorem 1.5(b) gives the one-edge probability asymptotic to e/n.'),
('Le · Hamiltonian Row Cycles in Almost Every Random Latin Square','https://hexagonmath.org/pdf/2612.04133v1','This preprint reports concentration of the edge count and joint estimates for pairs of edges.'),
('Bollobás, Janson & Riordan · Inhomogeneous random graphs','math/0504589','Independent-edge models motivate the limit. The Latin-square edges have dependencies.')],
related=('/problems/other-07.html','More on Latin squares'),files=['latin']),
dict(slug='queens',title='Local statistics of nonattacking queens',topic='Enumerative combinatorics',
question='In a board full of safe queens, how many pairs are a knight’s move apart?',
intro='Place one queen in every row and every column. No two may share a diagonal. Now forget how queens move and measure the horizontal and vertical gaps between pairs. A knight’s move has gaps one and two, in either order.',
tryit='Step through all 92 solutions on an eight-by-eight board. Lines connect the pairs with the chosen gaps. Change the gaps and compare the averages. The prediction concerns what happens as boards grow.',
variants=['1 × 2 · knight','1 × 3','2 × 3','1 × 4'],label='Eight nonattacking queens',
before=r'Choose uniformly among placements of \(n\) nonattacking queens on an ordinary \(n\times n\) board, counting distinct rotations and reflections separately. For fixed integers \(1\le a<b\), let \(X_{a,b}\) count unordered pairs with absolute coordinate differences \((a,b)\) or \((b,a)\). Let \(M_n\) be the expected number of common occupied squares of two independent such placements. We predict \(M_n\to M<\infty\) and, for any fixed finite list of distinct gap types,',
formula=r'(X_{a_1,b_1},\ldots,X_{a_k,b_k})\xrightarrow{d}\operatorname{Poisson}(4M)^{\otimes k}.',
after='Each limiting count should have the same Poisson distribution, a model for the number of rare events. The counts should also become independent. The probability of avoiding all k selected types would tend to exp(−4kM).',
evidence='Enumeration and exploratory sampling',introdata='All 14,772,512 solutions at order 16 were counted using reflection symmetry. The larger orders use 3,000 recorded states of a walk that permutes two or three rows. The entries are mean pair counts. Dependence, slow mixing and the choice of board sizes could bias the last two rows.',
table=[['Order','1 × 2','1 × 3','2 × 3','1 × 4'],[16,'4.064','4.088','3.486','3.420'],[120,'4.087','4.041','4.067','4.073'],[240,'4.037','4.158','4.015','3.991']],
attack='For each square, square its occupancy probability and sum over the board. This gives Mₙ. A gap type has eight orientations and four after identifying reversals. Can the probability that both squares are occupied be estimated from their individual probabilities at this small scale? Start with the 1 × 2 case.',
scope='The superqueen count and local knight-neighbour observations are earlier work. The proposed step is a joint Poisson law for arbitrary fixed offsets with one common parameter determined by overlap between independent boards.',
terms='n-queens, queenons, amazons, superqueens, knight neighbours, local offset counts, factorial moments, permutation overlaps and Poisson limits',
refs=[
('Simkin · The number of n-queens configurations','2107.13460','Asymptotic enumeration and a macroscopic distribution for queen placements.'),
('OEIS A051223 · Nonattacking superqueens','https://oeis.org/A051223','Counts placements with no pairs at a knight’s move.'),
('Piece of DIY · N-queens solution structure','https://pieceofdiy.com/queens/7-solution-structure/','Computational notes on the probability of a knight neighbour and short offsets. This is numerical evidence about a local event.'),
('Mukherjee · Fixed points and cycle structure of random permutations','1509.04552','Poisson results for overlaps under local regularity hypotheses. Diagonal exclusions obstruct direct application to these within-board pair counts.')],
related=('/problems/other-11.html','Another grid problem · No three in a line'),files=['queen_exact','queen_walk'])
]

BASE = 'https://simonrj.github.io'
SET = 'Simon’s Six: Six conjectures in combinatorics'

def home(r):
    """The interactive page of a problem. Its address is the one in every citation."""
    return '/simons-six/'+r['slug']+'/'

def cite_text(k, r):
    return f"S. Watts, “{r['title']},” Problem SS-{k:02d} in {SET}, Combinatorics Library, 21 December 2026. {BASE}{home(r)}"

def cite_bib(k, r):
    title = r['title'].replace('Latin','{Latin}').replace('The Price of Repetition','{The Price of Repetition}')
    return f"""@misc{{Watts2026SS{k:02d},
  author       = {{Watts, Simon}},
  title        = {{{title}}},
  howpublished = {{Problem SS-{k:02d} in \\emph{{Simon's Six: Six conjectures in combinatorics}}, Combinatorics Library, \\url{{{BASE}{home(r)}}}}},
  year         = {{2026}},
  note         = {{Conjecture posted 21 December 2026}}
}}"""

def source(u):
    return u if u.startswith('http') else 'https://arxiv.org/abs/'+u

def catalogue():
    """The six as open problems, in the format of assets/problems.js, so that they get the same pages as all the others."""
    here = lambda t: ' '.join(s for s in re.split(r'(?<=\.) (?=[A-Z])', t) if not re.search('examples? above', s))  # the examples are on the interactive page
    dollars = lambda t: t.replace('\\(', '$').replace('\\)', '$')
    out = []
    for k, r in enumerate(records, 1):
        pid = f'SS-{k:02d}'
        *setting, claim = re.split(r'(?<=\.) (?=[A-Z])', dollars(r['before']))
        film = long_films.entry(pid.lower()+'-problem')
        cite = dict(text=cite_text(k, r), bibtex=cite_bib(k, r), url=BASE+home(r), checked=True, note='')
        out.append(dict(
            id=pid, set='six', num=f'{k:02d}', title=r['title'], topic=r['topic'], status='open', label='Open',
            explain=r['question'], reviewed='2026-12-21', lean=False, leanStatus='none', leanLabel='No project listed', leanSupplement='',
            publication=dict(label='No solution listed', note='', url=''), sources=[source(u) for _, u, _ in r['refs']],
            page='/problems/'+pid.lower()+'.html', original=home(r),
            history=dict(posed_by='Simon Watts', posed_year=2026, solved_by=None, solved_year=None, checked=True, note='Proposed conjecture, posted 21 December 2026'),
            slots=[
                dict(kind='paper', name='Earlier work', title='What is already known?', meta='The closest results found, and what this question adds to them',
                     href='simons-six/literature/#'+r['slug'], state='available', badge='Review', action='Read the review', moreName='Papers and sources',
                     also=[dict(title=t, href=source(u)) for t, u, _ in r['refs']]),
                dict(kind='explained', name='Interactive example', title='Try it yourself', meta=r['label']+' · step through real examples, then see the evidence and where to start',
                     href=home(r)[1:], state='available', badge='Interactive', action='Open the example', quick='Try the interactive example →', also=[])],
            statement=dict(formal=dict(
                definitions=[' '.join(setting)] if setting else [], statement=claim+' $$'+r['formula']+'$$', note=here(r['after']), known=[here(r['introdata'])],
                table=dict(headers=[str(c) for c in r['table'][0]], rows=[[str(c) for c in row] for row in r['table'][1:]], caption=r['evidence']+'.'),
                source='Simon’s Six, '+pid+', posted 21 December 2026', sourceURL=BASE+home(r), checked=True,
                caveat='A proposed conjecture from an AI-assisted collection. The review found no earlier proof or counterexample, but cannot establish priority. The experiments have no formal verification.')),
            videos=dict(problem=dict(long=film)) if film else {},
            cite=dict(original=cite, solutions=[])))
    return out
