# OPAC-002: a repair of the small-rank step in Bringmann–Man–Rolen (arXiv:2209.12239v1)

Status: this library's own argument, written with Claude on 30 December 2026. It is not the authors' work,
it has not been refereed, and the authors have not confirmed the gap it repairs.
Every numerical inequality below is checked by [code/verify_small_m.py](code/verify_small_m.py) (ball arithmetic,
python-flint/Arb); the box bounds on derivatives of g come from [code/btab.py](code/btab.py).
Steps checked by hand only are marked (hand).

To rerun: `pip install python-flint mpmath`, then in `code/`: `python3 btab.py` and `python3 verify_small_m.py 0.02`
(about a minute). The finite check: `gcc -O3 -fopenmp finite_check.c -o finite_check -lm && ./finite_check 925275`
(about 20 minutes on 4 cores, 0.5 GB of memory), then `python3 recheck.py uncertain.txt`.

## 0. What is wrong in the paper
In the proof of Theorem 4.1, case m + 1/2 ≤ 1/β_n, the main term is M^{[6]}_{1,0,0,0,1}. By (3.55) its coefficient is
√3/(2π²) · f_2'(0) with f_2(u) = e^u (d/du)^2 (1+e^u)^{-1}, f_2'(0) = 1/8, i.e. √3/(16π²) = 0.0109683.
The paper prints 0.1082531754 = √3/16. With the paper's own error total (0.0284·2 + 0.0128 + 0.0115 = 0.0810 in its
normalisation) the quotient is 7.39 instead of 0.748, so case 1 is not proved. (Check: exact partition numbers give
D(m,n)/(√3/(16π²)·(m+1/2)β^5 e^{2C}) → 1 for small m; see [code/sanity.py](code/sanity.py).)
Case 2 uses 0.02167141828 = √3/(2π²)·0.2469769644 (π² present). Theorem 5.1 and the finite check do not use the number.

## 1. Statement proved here (Theorem A)
For n ≥ N0 = 925276 and every integer 0 ≤ m < 2√n:  D(m,n) := N(m,n) − N(m+1,n) > 0.
It takes the place of Theorem 4.1 in the proof of Theorem 1.6: it covers every m for which Theorem 4.1 is used
(m < 2√n), with an argument that does not need either case of the paper's proof. It does not prove Theorem 4.1's
full stated range (m up to β^{−3/2}/3 − 1/2, about n^{3/4}). Together with the paper's Theorem 5.1 (n ≥ 11523,
2√n ≤ m ≤ n−3) and the finite check (n ≤ 11522, all m ≤ n−3; 11523 ≤ n ≤ 925275, m < 2√n), Theorem 1.6 follows.
The finite check was rerun independently, see §6.

## 2. Notation
T = n − 1/24, β = π/√(6T), C = Tβ = π²/(6β), W = m + 1/2, u = Wβ ∈ [β/2, U], U = (2√N0 + 1/2)β(N0) < 2.5658
(decreasing in n). Z = β + iy, t = y/β, w = WZ = u + iut, a = 3Z/2.
g(z) = 1/(1+e^z); g'' is odd (g(z)+g(−z)=1), all even derivatives g^{(2l)} are odd. (hand)
P(q) = 1/(q;q)_∞. B_j(X,η) = sup{|g^{(j)}(z)| : 0 ≤ Re z ≤ X, |Im z| ≤ η} (table, rigorous boxes).
Parameters: t1 = 0.3, s0 = 1, L = 5.

## 3. Exact formulas (hand)
(3.1) D = (1/2π)∫_{−π}^{π} H(e^{−Z}) P(e^{−Z}) e^{nZ} dy  (paper (2.1),(3.2)),
      H(e^{−Z}) = Σ_{r≥1} (−1)^{r+1} e^{−wr − ar²}(2cosh(rZ) − 2)   [(q^{−r/2}−q^{r/2})² = 2cosh(rZ)−2].
(3.2) P(e^{−Z}) = √(Z/2π) exp(π²/(6Z) − Z/24) P(e^{−4π²/Z})  (Dedekind η).
(3.3) Gaussian representation: γ(s) = e^{−s²/(6Z)}/√(6πZ), ∫_R γ = 1, ∫_R γ(s)e^{irs}ds = e^{−ar²}; hence for j ≥ 1,
      S_j := Σ_r (−1)^{r+1} r^j e^{−wr−ar²} = (−1)^j ∫_R γ(s) g^{(j)}(w − is) ds  (Fubini; Re w = u > 0).
      |γ(s)| = e^{−s²/(6β(1+t²))} / (√(6πβ)(1+t²)^{1/4}).
(3.4) 2cosh x − 2 = Σ_{l≥1} 2x^{2l}/(2l)!, so H = Σ_{l=1}^{L−1} (2Z^{2l}/(2l)!) S_{2l} + E_L,
      |E_L| ≤ (2|Z|^{2L}/(2L)!) Σ_r r^{2L} e^{−1.5βr² − ur} cosh(r|Z|).
(3.5) Mittag-Leffler: g(z) = 1/2 − Σ_{k odd} 1/(z − iπk); for Re z = u > 0, j ≥ 1:
      |g^{(j)}(z)| ≤ j! [u^{−j−1} + 2(1−2^{−j−1})ζ(j+1)/π^{j+1}].
(3.6) Schläfli: I_ν(x) = (1/2πi)∫_{Hankel} s^{−ν−1} e^{(x/2)(s+1/s)} ds; with ν = −7/2,
      e^{−x}√(2πx) I_{−7/2}(x) = 1 − 6/x + 15/x² − 15/x³ − e^{−2x}(1 + 6/x + 15/x² + 15/x³).

## 4. Main term
Split |y| ≤ β (major) and β ≤ |y| ≤ π (minor). On the major arc, by (3.2), the integrand is
√(Z/2π) e^{TZ + π²/(6Z)} H (1+ε), |ε| ≤ P(e^{−2π²/β}) − 1 ≤ 2e^{−2π²/β} (since Re(1/Z) ≥ 1/(2β)).
Main term: g''(u)·I with I = (1/2π)∫_{|y|≤β} √(Z/2π) Z² e^{TZ+π²/(6Z)} dy = (2π)^{−1/2} β^{7/2} 𝓘,
𝓘 = (1/2πi)∫_{1−i}^{1+i} s^{5/2} e^{C(s+1/s)} ds = I_{−7/2}(2C) − (two horizontal Hankel pieces Im s = ±1, Re s ≤ 1).
On those pieces Re(s+1/s) = σ + σ/(σ²+1) ≤ 3/2 − (7/8)(1−σ) (derivative ≥ 7/8) and |s|^{5/2} ≤ (v+2)³, v = 1−σ,
so their total is ≤ (1/π) e^{3C/2} (8/a + 12/a² + 12/a³ + 6/a⁴), a = 7C/8. (hand)
Normalising by N0' = (2π)^{−1/2}β^{7/2}e^{2C}/√(4πC): main ≥ g''(u) λ0 with λ0 = 0.99757… (C ≥ C0 = 1233.70; both pieces
are monotone in C). [verify_small_m.py]

## 5. Error terms (all normalised the same way; t = τ/√C; the bounds are taken at C0, valid for all C ≥ C0)
Write D − g''(u)I = (1/2π)∫_{|y|≤β} √(Z/2π)e^{TZ+π²/(6Z)} [H(1+ε) − Z²g''(u)] dy + (minor arc), and for |t| ≤ t1
H − Z²g''(u) = E_L + Σ_{l=2}^{4} (2Z^{2l}/(2l)!) S_{2l} + Z²(S_2 − g''(w)) + Z²(g''(w) − g''(u)).
Weight: |√(Z/2π) e^{TZ+π²/(6Z)}| = (2π)^{−1/2}β^{1/2}(1+t²)^{1/4} e^{2C − Ct²/(1+t²)}.
For C ≥ C0 and |t| ≤ t1: 1+t² ≤ m(τ) := min(1+τ²/C0, 1+t1²) and e^{−Ct²/(1+t²)} ≤ e^{−τ²/m(τ)}.
(E1) |g''(w) − g''(u)| ≤ u|t| B_3(u_b, u_b|t|)  (segment u → u+iut).                          → A1 = J1/√(πC0)
(E2) S_2 − g''(w) = ∫_R γ(s)[g''(w−is) − g''(w)]ds. Over |s| ≤ s0 subtract the odd functions g''(−is) and
     −isw∫_0^1 g''''(θw)dθ (integrals 0); the rest is w(−is)∫∫[g''''(θw − iσs) − g''''(θw)] so
     |inner| ≤ (|w|/2)∫|γ| s² B_5(u_b, u_b|t| + |s|) ds; outer |s|>s0 ≤ 2(2/u³ + 0.1357)∫_{|s|>s0}|γ| (by (3.5)). → A2 = 3β0 J2/√π
(E3) S_{2l} = ∫_{|s|≤s0} γ [g^{(2l)}(w−is) − g^{(2l)}(−is)] + outer, |…| ≤ |w| B_{2l+1}(u_b, u_b|t|+|s|).   → A3
(E4) |E_5| ≤ (2(β√(1+t1²))^{10}/10!) e^{1.48β} [Γ(5.5)/(2(1.45β)^{5.5}) + (5/(1.45eβ))^5]
     (−0.5βr + 1.0441βr ≤ 0.05βr² + 1.48β; Σ unimodal ≤ ∫ + max). (hand)
(crude) t1 < |t| ≤ 1: |H| ≤ 4Σ_r e^{−βr²} ≤ 2√(π/β), |Z|²g''(u) ≤ 2β²·0.1, weight ≤ e^{−C t1²/(1+t1²)}.
(minor) log P(|q|) − log|P(q)| ≥ 1/(1−|q|) − 1/|1−q| ≥ σ := 1/(1−e^{−β}) − 1/|1−e^{−β(1+i)}| ≥ (1−1/√2)/β − 0.52 for
     |y| ∈ [β,π]; so |minor| ≤ √2·1.01·e^{2C−σ}. (hand)
The errors split as u·A(u_b) + B(β) with A = A1+A2+A3 (A2 ∝ β, A3 ∝ β^{2l−2}) and B the u-free terms
(E4, outer tails with u ≥ β/2, crude, ε, minor); B(β) and B(β)/β increase with β on (0, β0]. (hand)
On each u-interval [u_a,u_b] (width 0.02, 129 intervals up to U) we use g''(u)/u ≥ e^{u_a}(e^{u_a}−1)/(u_a(1+e^{u_b})³)
and check  max(u_a, β0/2)(c λ0 − A) > B(β0).  Result: holds on every interval; (errors)/(main) ≤ 0.120 (worst near u = U),
≤ 0.024 for u ≤ 0.1.  Log: [runs/verify_small_m.log](runs/verify_small_m.log).

## 6. Finite range (rerun of the authors' check)
[code/finite_check.c](code/finite_check.c): exact p(k), k ≤ 925275 (multi-limb pentagonal recurrence); D(m,n) by (5.2) in double with a
rigorous a-priori rounding bound; pairs not certified are rechecked exactly (code/recheck.py, FLINT p(n)).
Result (30 Dec 2026, ~20 min on 4 cores): 1,251,880,217 pairs; 1,251,845,765 certified D > 0; the other 34,452
are exactly D = 0 (all n ≤ 11522, m = n−4, n−6, n−8, …); none negative. p(925275) from the recurrence agrees with
FLINT's independent value (top 53 bits). Logs: [runs/finite_check_925275.log](runs/finite_check_925275.log), [runs/recheck_uncertain.log](runs/recheck_uncertain.log); the zero cases are listed in runs/uncertain_925275.txt.gz.

## 7. What is not checked by us
- Theorem 5.1 (m ≥ 2√n) is the authors' argument; it rests on Lemma 2.4 (|C| ≤ 81 in an explicit Rademacher-type
  bound), which the paper states without proof. We did not re-derive Lemma 2.4 or re-run the computer checks inside 5.1.
- Theorem 1.5 (Stanton's conjecture from Conjecture 1.4) is from the earlier paper [6], not checked here.
- The B_j tables, J-integrals and constants are machine-checked with ball arithmetic; the analytic inequalities in
  §3–§5 are checked by hand only (marked (hand)), and identities in §3 spot-checked numerically ([code/identities.py](code/identities.py)).
