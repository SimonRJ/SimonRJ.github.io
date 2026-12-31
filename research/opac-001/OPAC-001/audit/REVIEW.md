# Private technical review of the 8,439-wire draft

This record addresses the four mathematical questions raised in the review. It is separate from the Lean reports. No full line-by-line audit of the manuscript is claimed.

## Corollary 8.2

In the group with zero-based number j, the quotient coordinates occupy indices 3j+2 and 3j+3. Each is at most twice the smaller index of the two source positions it encodes. Each quotient is at most a quarter of its source sum. Hence the total cost of the quotients is bounded by half of the original prefix weight. Zero multiplicity is distinct from absence, since the digit of (0,0) is 1+4m. The largest possible digit is 4+4(2m−1)=8m. The four digits and the auxiliary digit make an integer at most B(8m+1)^4−1. Its index is 3j+1, at most 4k. The second coordinate of the first pair is always free, even for D=1.

Write W=prefix+V+kT for the old nonsquare weight and W' for the unfilled new weight. Then 2W'≤W+V−kT+8Ck². The square difference is at most 13k²−kD on either side of D=4k. A negative area deficit would imply W−V+2kD<(26+8C)k², so both D and T are bounded by Ak. Also E≤max(D,3k)≤Ak and V≤ET. Therefore n≤3(Ak)², contrary to the size condition. Equality at the stated threshold is included. Filling with area n−E²−W' is valid and erasing this component before decoding is unambiguous. Euclidean division recovers the digit, quotient and difference at each nonblank site. The tail starts after exactly 3k output pairs regardless of D.

At a failed first index the first difference is between −13 and 13. The quotient and remainder on division of the new first entry by three give the base-28 code and j−2. The base-28 remainder is in [1,27]. The larger entry at j remains larger by at least one, so restoration uses the correct side. The new entry at position one is at most 84B−1 and the total there increases by at least 168B. Diagrams with no later witness belong to the narrow class. For any fixed B, each of the two classes contributes at most 1/B for sufficiently large n. The limit follows by choosing B before n. The complement estimate with B=2 uses floor(x)≥x−1. For moment order r integral, the tail term decays as n^(r−(2r+1)/2). A fixed first-position orbit has h upward and h+1 downward steps by summing the signed changes, yielding the displayed moment and the two stated means.

The integer tests in strip_inverse.py include short squares, exact or near-threshold areas, missing coordinates and both signs of the lead. The tests supplement these inequalities.

## Corollary 10.2

For each involution, s and B0 have the same parity by orbit pairing and quotient symmetry. Raising the central defect by t=max(0,s−|B0|)/2 increases c0 by t and decreases c1 and c−1 by t. When b1=0, a0≥0 and capacity is automatic. The only extra constraint is t≤a1, equivalent to a1≥0 and s≤|B0|+2a1. When b1>0, a1=−b0−b2, so either feasible test forces b0=b2=0. The original test also forces t=0. In the threshold formulation s≤B0−2b1 already forces t=0. Both tests now reduce to the same central capacity. The cost increment is 2(p−1)t. The pair of examples in the draft checks equality, failure at the next attainable parity and the cost of increasing s while feasible. The formal entry points include fixedOptimum and fixedPrice.

## Proposition 11.2

Once the minimum exceptional inventory is fixed, only central copies can be invariant. If both central types occur then c0+d0=s, so all central copies are invariant. Indeed if d0>0 and t=0 then B0<0 and c0=0 under feasibility. If t>0 then b1=0 and c0+d0=|B0|+2t=s. Thus f=min(s,c0) and g=s−f are forced. For a fixed deck, two assignments inducing the same permutation differ by a weight-preserving automorphism commuting with reflection and succession. A copy has distinct weights and its weight set determines its type and centre. Mapping an entire copy to a prescribed equal copy leaves no rotation choice. Free central pairs permit swaps, invariant copies permit only permutations within type, and matching the positive centres forces the negative ones. This yields exactly the denominator in the proposition.

The second check fixes the order of the residue-zero column and enumerates every choice for the other columns before filtering reflection. No deck counts or stabiliser sizes enter this enumeration. The predicted count and threshold are evaluated separately. The full ranges and outputs are recorded in enumerate_actions.py and actions.txt. No discrepancy was found. This finite check cannot establish a universal formula by itself.

## Verification scope

Read the current wire table and the stored-wires archive note together. The earlier 850 entries are a distinct development. The 140 initial addresses within the 10,423 are outside current.tsv. The formal claims should be read against the types, hypotheses and axiom reports in the project readbacks. A dependency list is not a proof that a mathematical interpretation of a definition is correct.
