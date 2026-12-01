# Text taken out of the paper on 29 November 2026

**Note of 30 November 2026.** The folder `lean/` now has one statement and one proof for each result of
the paper. The Lean file names in this file are those of 29 November; `git show 904efdf:lean/<file>`
prints them. Of what this file describes, the following is no longer in Lean: the elementary proof of
Theorem 1 (a) below (`FourSq.lean`, `OLH_law.lean`, `OLH_law_cases.lean`) and the cyclic designs. The
designs from circulant blocks are now checked through Propositions 1 and 2 (`lean/Theorem2/`). The
proofs of Lemmas 2 and 4, of Theorem 5 and of Theorem 3 (a) are now in `lean/Theorem4/Product.lean`,
`lean/Theorem4/OrthogonalArray.lean`, `lean/Theorem5/` and `lean/Theorem3/Rule.lean`.

On 29 November 2026 the paper was shortened to five theorems. Revision 1529 of the manuscript is the
last one with the text below, and the numbers of theorems, propositions and sections in it are those
of revision 1529; the map to the current numbers is at the end.

What was cut and why:

* Section 5, "Why we believe it": two facts and a heuristic count. The count is a heuristic, and the
  mean and the count were never formally verified. Lemma 3, which the first fact rests on, was proved in
  Lean (`lean/mathlib/OLH_lemma3.lean`, removed later that day; see the end of this file).
* Lemma 1 in its general form (q^d runs for a prime power q). The paper now states only the case of
  cubes of primes, which is all that the growth theorem uses and which is in core Lean (`exists_cube`).
  The general form was proved in `lean/mathlib/OLH_lemma1.lean` (removed later that day; see the end of
  this file).
* The cyclic designs of Appendix A. The designs from circulant blocks have more columns at every run
  size up to 61; the cyclic designs stay in `designs/designs_many.txt` and are checked in Lean.
* The description of the variant of the rule for 64 runs. The design stays in the paper and in
  `designs/olh64_60_rule.txt`.
* Corollaries 1 and 2 as separate statements. Their content is now in Theorem 1 and the remarks on it.

## Section 5: why we believe Conjecture 1

Why we believe it. The conjecture holds for n = 4, for every n = 2^m with m ≥ 4 a power of 2 (Theorem 4), and at 28 and 40 runs, which were within reach of a search; the smallest open cases are 52 and 88 runs. For every n that Theorem 1 allows, the border equation u² + r² = 2(n² − 1)/3 has a solution, so what remains is to find sequences a and b that satisfy the equations of Proposition 2. Three observations suggest that such sequences exist.

There is no congruence obstruction. For all arrangements of a and b the numbers P_a(s) + P_b(s) + u² + r² are divisible by 4 and add up to zero over s, and when a contains two pairs ±v and ±(v + 2), the differences between arrangements span the lattice of all such vectors (Lemma 3).

The target is the mean. Over all arrangements, the mean of P_a(s) + P_b(s) is exactly −(u² + r²) for every s.

A count predicts many solutions. It models the squared Fourier coefficients of random arrangements of a and b as independent exponential variables. For the six choices of the border and of the values of a that were searched completely at 28 runs it predicts 188 to 225 solutions each and 1,248 in all, where the searches found 126 to 264 each and 1,074 in all, and the predicted number keeps growing with n.

The count is a heuristic, not a proof: it cannot exclude an obstruction of another kind that the known cases do not show. If the conjecture is true, Theorem 1 determines exactly which multiples of 4 reach n − 2 columns. The analogous question for Hadamard matrices, whether Legendre pairs exist for every odd length (Kotsireas et al. 2023), is open.

## Lemma 3 (Lean: `lemma3` in `lean/mathlib/OLH_lemma3.lean`, in the repository up to commit cf5db55)

Lemma 3 (no congruence obstruction). Let q = 2m + 1 ≥ 5, let v ≥ 1 be odd, and let a be a list of q odd integers that contains v, v + 2, −v and −v − 2. For an arrangement x of a let P_x be the vector (P_x(1), …, P_x(m)). Then the integer combinations of the differences P_x − P_y, over all arrangements x and y of a, are exactly the integer vectors whose entries are divisible by 4 and add up to zero.

Proof. Write x_t = 2k_t + 1. Then P_x(s) = 4 Σ_t k_t k_(t+s) + 2 Σ_t x_t − q, and P_x(1) + … + P_x(m) = ((Σ_t x_t)² − Σ_t x_t²)/2. The sums Σ_t x_t and Σ_t x_t² are the same for all arrangements, so every difference has entries that are divisible by 4 and add up to zero. For the converse let e_1, …, e_m be the unit vectors and let 2 ≤ s ≤ m. Take an arrangement x with −v − 2 and −v at the positions 0 and 1 and with v and v + 2 at the positions s and s + 1. Let x′ be x with the entries at 0 and 1 exchanged, x″ with the entries at s and s + 1 exchanged, and x‴ with both pairs exchanged. The vector D = P_x‴ − P_x′ − P_x″ + P_x is a combination of differences. Every term of P_x is a product of two entries of x, so D keeps only the products of an entry at position 0 or 1 with an entry at position s or s + 1. These four pairs of positions are s, s + 1, s − 1 and s places apart, and for s = m they are m, m, m − 1 and m places apart. With (x_0 − x_1)(x_s − x_(s+1)) = 4 this gives D = 4(2e_s − e_(s−1) − e_(s+1)) for s < m and D = 4(e_m − e_(m−1)) for s = m. The sum of these vectors from s to m is 4(e_s − e_(s−1)), and the vectors 4(e_s − e_(s−1)) with s = 2, …, m span all integer vectors whose entries are divisible by 4 and add up to zero. ∎

## Lemma 1 in its general form (Lean: `lemma1` in `lean/mathlib/OLH_lemma1.lean`, in the repository up to commit cf5db55)

Lemma 1. Let q be a prime power and d ≥ 2, and put N = (q^d − 1)/(q − 1). Then k*(q^d) ≥ ⌊N/d⌋ · k*(q).

Proof. Let F be the field with q^d elements, α a generator of its multiplicative group, and λ a non-zero linear map from F to its subfield F_q, for example the trace. Put t = ⌊N/d⌋ and L_e(x) = λ(α^e x) for e = 0, …, td − 1. Two facts are used. First, for e ≠ e′ in this range α^(e − e′) is not in F_q, because 0 < |e − e′| < N and the non-zero elements of F_q are the powers of α^N. So L_e and L_e′ are linearly independent over F_q, and the pair (L_e(x), L_e′(x)) takes every value in F_q × F_q exactly q^(d−2) times. Second, 1, α, …, α^(d−1) is a basis of F over F_q, hence so is α^(dm), …, α^(dm+d−1) for every m, and x ↦ (L_dm(x), …, L_(dm+d−1)(x)) is a bijection from F to the d-tuples over F_q.

Let φ_1, …, φ_p be the columns of an OLH(q, p), written as maps from F_q to the levels −(q − 1), …, q − 1. For m = 0, …, t − 1 and j = 1, …, p define a column with one entry for every x in F:

    D_(m,j)(x)  =  Σ_{r=0}^{d−1}  q^r · φ_j( L_(dm+r)(x) )

Write φ_j(s) = 2ψ_j(s) − (q − 1) with ψ_j a bijection from F_q to {0, …, q − 1}. Then D_(m,j)(x) = 2 Σ_r q^r ψ_j(L_(dm+r)(x)) − (q^d − 1), and by the second fact the sum runs through all integers from 0 to q^d − 1, written in base q. So every column is a permutation of the levels for q^d runs. The inner product of two different columns D_(m,j) and D_(m′,j′) is the sum over r and r′ of q^(r+r′) times Σ_x φ_j(L_(dm+r)(x)) φ_j′(L_(dm′+r′)(x)). If dm + r ≠ dm′ + r′, this inner sum is q^(d−2) (Σ_s φ_j(s)) (Σ_s φ_j′(s)) = 0 by the first fact. If dm + r = dm′ + r′, then m = m′ and r = r′, so j ≠ j′, and the inner sum is q^(d−1) Σ_s φ_j(s) φ_j′(s) = 0. So the tp columns form an OLH(q^d, tp). ∎

Relation to known constructions. Lemma 1 is the construction of Steinberg and Lin (2006) and of Pang, Liu and Lin (2009) without the rotation step, and for d = 3 Sun and Tang (2017, Theorem 2) get more columns from the same array. Lemma 1 is stated because its proof is short and Theorem 6 needs no more.

## Appendix A: cyclic designs (file `designs/designs_many.txt`)

Cyclic designs. Fix k, and split the n runs into cyclic sequences, called orbits, whose lengths divide k. Take one column g, and let column j be g with every orbit rotated by j places, for j = 0, …, k − 1. The inner product of columns i and i + s then depends only on s: it is the sum F(s), over the orbits, of the products of entries that are s places apart. So the k columns are mutually orthogonal as soon as F(s) = 0 for s = 1, …, ⌊k/2⌋. These are about k/2 equations, where a design without structure has k(k − 1)/2. The program circm.c solves them exactly: it lists the arrangements of each orbit and meets in the middle over the orbits. It finds a design with 9 columns for every admissible n from 20 to 63, in less than a second each, and one with 11 columns for most of them. The designs from two or four circulant blocks have more columns for each of these run sizes up to 61, so Table 1 does not list the cyclic designs.

## Section 4.3: other powers of two

Other powers of two. For 32 and 64 runs Theorem 1 excludes n − 2 columns. A variant of the rule, in which the weights are the real and imaginary parts of Gaussian integers and V = F_2² × K with K of 16 elements, gives an orthogonal Latin hypercube with 64 runs and 60 columns, so k*(64) is 60 or 61. We have no proof that the variant works in general, and we know no rule for 32 or 128 runs. The program rule.py builds the designs of Theorem 4 and cito.py the design with 64 runs; the designs with 16, 64 and 256 runs are in the files olh16_14_rule.txt, olh64_60_rule.txt and olh256_254_rule.txt.

## Section 3: Corollaries 1 and 2 as they were stated

By the classical theorem on sums of two squares, such a solution exists exactly when every prime p ≡ 3 (mod 4) divides 3(n² − 1) to an even power. So k*(n) ≤ n − 3 unless the equation has a solution.

Corollary 1. Let n be divisible by 4.

- If a prime p ≡ 3 (mod 4) divides 3(n² − 1) to an odd power, then k*(n) ≤ n − 3.
  - k*(n) ≤ n − 3 for every n ≡ 0 or 8 (mod 12). So n − 2 columns are possible only for n ≡ 4 (mod 12).
  - For n = 12m + 4 the equation of Theorem 1 is solvable exactly when 4m + 1 and 12m + 5 are both sums of two squares.
  - k*(n) ≤ n − 3 for almost every multiple of 4. Of the 100 multiples of 4 up to 400, 79 are excluded by the first statement, and the first that are not excluded are 4, 16, 28, 40, 52 and 88.

Proof. The first statement is Theorem 1 with the classical theorem on sums of two squares. For the second, take p = 3 when 12 divides n. When n ≡ 8 (mod 12), n − 1 ≡ 3 (mod 4) is prime to 3 and to n + 1, so a prime p ≡ 3 (mod 4) divides it, and with it 3(n² − 1), to an odd power. For the third, 3(n² − 1) = 9(4m + 1)(12m + 5), and the two factors are coprime. For the fourth, n − 2 columns need 4m + 1 to be a sum of two squares, and such numbers have density zero (Landau 1908). ∎

Corollary 2.

- An OLH(n, n − 1) with n ≥ 3 can exist only if n is an odd perfect square that is not divisible by 3. So k*(n) ≤ n − 2 for every other n.
  - If n ≡ 5 (mod 8), then k*(n) ≤ n − 3.
  - If n ≡ 7 (mod 8), then k*(n) ≤ n − 4.
  - If n ≡ 0 (mod 4) and 3(n² − 1) is not a sum of two squares, then k*(n) ≤ n − 3. By Corollary 1 this covers every n ≡ 0 or 8 (mod 12); up to 64 runs it also covers n = 64.
  - If n ≡ 13, 17 or 21 (mod 24), then k*(n) ≤ n − 4.
  - If n ≡ 19 (mod 24), then k*(n) ≤ n − 3.

## Numbering: revision 1529 and the current paper

| Revision 1529 | Current paper |
|---|---|
| Theorem 1 (two-squares law), Corollary 1 | Theorem 1 (a) and the remarks on it |
| Theorem 2 (rational quadratic forms) | Proposition 6 (Appendix C) |
| Corollary 2, parts 1, 2, 3, 5, 6 | Theorem 1 (b) |
| Corollary 2, part 4 | Theorem 1 (a) |
| Theorem 3 (16, 28, 29 and 40 runs) | Theorem 2 (a) |
| Theorem 5 (n − 4 columns), Corollary 3 | Theorem 2 (b) |
| Theorem 4 (the rule) | Theorem 3 |
| Theorem 6 (odd run sizes), Corollary 4 | Theorem 4 (a) |
| Theorem 7 (a), (b) | Theorem 4 (b), (c) |
| Proposition 6 (distances), parts (a) to (c) | Theorem 5 |
| Corollary 5 | Corollary 1 |
| Proposition 1 (stacking) | Proposition 4 |
| Proposition 2 (two circulant blocks) | Proposition 1 |
| Proposition 3 (contrasts) | Proposition 3 |
| Proposition 4 (product) | Proposition 5 |
| Proposition 5 (four circulant blocks) | Proposition 2 |
| Lemma 1 (q^d runs) | not in the paper; Lemma 1 is now the case of cubes of primes |
| Lemma 2 | Lemma 2 |
| Lemma 3 | not in the paper |
| Sections 3.1 and 3.2 | Section 3 |
| Sections 4.2 and 4.5 (circulant blocks) | Section 4.1 |
| Section 4.3 (the rule) | Section 4.2 |
| Sections 4.1, 4.4 and 4.6 (stacking, product, growth) | Section 4.3 |
| Section 4.7 (distances) | Section 5 |
| Section 5 (the conjecture and open questions) | Section 6 |
| Table 1 (all run sizes up to 61) | Table 2, in Appendix A |
| Table 2 (verification) | Table 3 |
| – | Table 1, the short table of Section 1.1 |

## Later on 29 November 2026: the doubling step, and what moved

Section 4.2 now has the doubling step (Proposition 4) and Theorem 3 with the parts (a), (b) and (c).
To keep the paper to the designs that carry a theorem, three things moved; nothing was unproved.

* **Printed sequences.** Appendix A prints only the designs of Theorem 2 (16, 28, 29 and 40 runs from two
  circulant blocks, 52 and 56 runs from four) and the design with 11 runs. The sequences and borders of
  the other 8 + 25 designs from circulant blocks, as the paper printed them before, are in
  `designs/sequences.txt`; the full designs are in `designs/designs_many.txt` and `designs/designs_fc.json`,
  and their Lean theorems are unchanged (`lean/OLH_many.lean`, `lean/OLH_fc.lean`, `lean/OLH_fc2.lean`).
* **Theorem 2 (b) for 32 and 40 runs.** The designs with n − 4 columns for 32 and 40 runs from four
  circulant blocks (`exists_olh_32_28`, `exists_olh_40_36`) are no longer in the statement of Theorem 2.
  For 32 runs, Theorem 3 (b) gives the same 28 columns by a rule; for 40 runs Theorem 2 (a) has 38.
  Both designs are still named in Section 5, because they attain the distance bound (`dist_32_28`,
  `dist_40_36`).
* **The proof of Theorem 4** is in Appendix C, with its tools as Lemmas 1 to 4.

| Before | Now |
|---|---|
| Proposition 4 (stacking) | Lemma 1 (Appendix C) |
| Proposition 5 (product) | Lemma 2 (Appendix C) |
| Lemma 1 (cubes of primes) | Lemma 3 (Appendix C) |
| Lemma 2 (orthogonal arrays) | Lemma 4 (Appendix C) |
| Proposition 6 (quadratic forms, Appendix C) | Proposition 5 (Appendix B) |
| Appendix B (the design with 11 runs) | part of Appendix A |
| Theorem 3 | Theorem 3 (a) |
| – | Proposition 4 (doubling), Theorem 3 (b) and (c) |

## Later on 29 November 2026: shorter proofs

Four proofs of the paper were replaced by shorter ones that rest on known theorems. The statements did
not change, and the Lean proofs of the repository still follow the longer arguments below, except where
noted. Revision 1790 of the manuscript is the last one with this text; the numbers are those of the
current paper.

* **Theorem 5 (distances).** The paper now projects the unit vectors onto the space orthogonal to the
  columns and to the all-ones vector and applies Jung's theorem. The proof below is a direct
  computation, and it is the one that is formalised (`lean/mathlib/OLH_maximin.lean`,
  `lean/mathlib/OLH_maximin_converse.lean`). The program `programs/distances/jung.py` checks the steps of
  the new proof on every design of the repository.
* **Theorem 1 (a), n − 2 columns.** The paper now derives it from Proposition 5. The elementary proof
  below is the one in core Lean (`two_squares_of_four_dvd` in `lean/OLH_law_cases.lean`, with
  `lean/OLH_law.lean` and `lean/FourSq.lean`); the proof through Proposition 5 is `law_of_four_dvd_hasse` in
  `lean/mathlib/OLH_theorem1a.lean`.
* **Theorem 3 (a), orthogonality.** The paper now writes the coefficient matrix as the array of
  Proposition 1 without a border (`programs/rule/blocks.py` checks this for 16 and 256 runs). The
  argument below compares the coefficients of two columns contrast by contrast; the Lean proof
  (`ruleDesign_isOLH` in `lean/RuleMain.lean`) is of this kind.
* **Lemmas 2 and 4 (Appendix C).** The paper now quotes Lin, Bingham, Sitter and Tang (2010, Theorem 1)
  and Lin, Mukerjee and Tang (2009). The proofs below are short and are the ones in Lean (`prod_isOLH`
  in `lean/OLH_product.lean`, `oa_isOLH` in `lean/OLH_oa.lean`).
* **Appendix B, multiples of 4.** The remark that used the Hasse–Minkowski theorem was replaced by a
  direct one.

### Theorem 5: the direct proof

Proof. Let x\_1, …, x\_n be the runs. Write b\_ij for the inner product of x\_i and x\_j, and e\_ij = b\_ii + b\_jj − 2b\_ij for their squared distance. The columns are mutually orthogonal, have squared length S and sum to zero. So Σ\_j b\_ij = 0 for every i, Σ\_i b\_ii = kS, and Σ\_r b\_ri b\_rj = S b\_ij for all i and j. By the last identity, Σ\_r (b\_ri − b\_rj)² = S e\_ij. The terms r = i and r = j of this sum add up to at least e\_ij²/2, so e\_ij ≤ 2S. The three identities also give Σ e\_ij = 2nkS and Σ e\_ij² = 2n Σ\_i b\_ii² + 2k²S² + 4kS², where the sums without an index run over all i and j. Since n Σ\_i b\_ii² ≥ (Σ\_i b\_ii)² = k²S², this gives Σ e\_ij² ≥ 4k(k + 1)S².

(1) The bound. Let m be the smallest e\_ij with i ≠ j. Then (e\_ij − m)(2S − e\_ij) ≥ 0 for all i ≠ j. Summing over these pairs gives Σ e\_ij² ≤ 4nkS² − 2n(n − 1 − k)Sm. With the lower bound for Σ e\_ij² this is n(n − 1 − k)m ≤ 2(n − 1 − k)kS, and n − 1 − k is positive.

(2) The classes give the two distances. Suppose that the runs split into classes as in the theorem, and put s = n/(n − k). Let σ\_ij be 1 when i and j are in the same class and 0 otherwise, let δ\_ij be 1 when i = j and 0 otherwise, and put R\_ij = sS δ\_ij − S σ\_ij − s b\_ij. Every column sums to zero on every class, so Σ\_j σ\_ij b\_ij = 0, and with the identities above Σ\_j R\_ij² = sS R\_ii for every i. So no R\_ii is negative. Their sum is nS(s − 1) − skS = 0, so every R\_ii is zero, and then every R\_ij is zero. This says b\_ij = S(δ\_ij − σ\_ij/s), and the two distances follow.

(3) The converse. If no e\_ij with i ≠ j is below 2kS/n, both inequalities used in step 1 are equalities. So b\_ii = kS/n for every i, and (e\_ij − 2kS/n)(2S − e\_ij) = 0 for all i ≠ j. Let σ\_ij be 1 when i = j or e\_ij = 2S, and 0 otherwise. Because e\_ij = b\_ii + b\_jj − 2b\_ij, this says n b\_ij = nS δ\_ij − (n − k)S σ\_ij. Then Σ\_j b\_ij = 0 gives (n − k) Σ\_j σ\_ij = n, and Σ\_r b\_ri b\_rj = S b\_ij gives (n − k) Σ\_r σ\_ir σ\_rj = n σ\_ij, so σ\_ij = σ\_jl = 1 implies σ\_il = 1. Hence the runs split into classes of n/(n − k) runs, with σ\_ij = 1 exactly for two runs of the same class. The columns are orthogonal with squared length S, so Σ\_j b\_ij x\_j = S x\_i, and with the formula for b\_ij this is Σ\_j σ\_ij x\_j = 0: every column sums to zero on every class. ∎

### Theorem 1 (a): the elementary proof for n − 2 columns

Now suppose that a design with n − 2 columns exists.

1. The n − 2 columns and the all-ones vector e are n − 1 mutually orthogonal vectors in ℤⁿ, because every column sums to zero. The columns have squared length S and e has squared length n.
2. By Lagrange's theorem S = h₀² + h₁² + h₂² + h₃². The four vectors (h₀, h₁, h₂, h₃), (−h₁, h₀, h₃, −h₂), (−h₂, −h₃, h₀, h₁) and (−h₃, h₂, −h₁, h₀) are mutually orthogonal with squared length S. Take the first n − 4 columns four at a time and combine each group with these coefficients. The result is n − 4 mutually orthogonal vectors of squared length S², all orthogonal to the last two columns and to e. This step needs n − 4 to be divisible by 4.
3. A vector o in ℤᵈ⁺¹ whose squared length is a square μ² can be removed together with one dimension. Reflect o onto μ or −μ times the last unit vector, and multiply by an integer c ≠ 0 that clears the denominator. Every vector orthogonal to o is sent to a vector with last coordinate 0, and all inner products between such vectors are multiplied by c². Doing this n − 4 times removes the vectors of step 2.
4. Three mutually orthogonal vectors p, q, r remain in ℤ⁴. Their squared lengths are ν²S, ν²S and ν²n for an integer ν ≠ 0.
5. Read p, q, r as quaternions, and let u and s be the imaginary parts of q p̄ and r p̄. By Euler's four-square identity, u and s are orthogonal vectors in ℤ³ with |u|² = (ν²S)² and |s|² = ν⁴Sn. If u₁ = u₂ = 0, then s₃ = 0 and |s|² = s₁² + s₂². Otherwise (s₁u₂ − s₂u₁)² + (s₃ν²S)² = |s|²(u₁² + u₂²), and multiplying both sides by u₁² + u₂² gives two squares whose sum is nS times a non-zero square. In both cases x² + y² = nS z² with z ≠ 0, and 9nS = 3n²(n² − 1).

By the classical theorem on sums of two squares, the equation has such a solution exactly when every prime p ≡ 3 (mod 4) divides 3(n² − 1) to an even power. When 12 divides n, the prime 3 divides 3(n² − 1) exactly once. When n ≡ 8 (mod 12), the number n − 1 ≡ 3 (mod 4) is prime to 3 and to n + 1, so some prime p ≡ 3 (mod 4) divides it, and with it 3(n² − 1), to an odd power. ∎

### Theorem 3 (a): orthogonality of the coefficient vectors, contrast by contrast

The columns u(g) and u(g′) share the contrasts (0, y) with g τ^(−e) = g′ τ^(−e′) and the contrasts (1, y) with g γ τ^e = g′ γ τ^e′. So the inner product of their coefficient vectors is the sum, over the j with τ^j = g/g′, of the coefficient of z^j in p(z) p(1/z) + q(z) q(1/z). For g ≠ g′ every such j is non-zero, and the sum is zero. The same holds for v(g) and v(g′). For u(g) and v(g′) the contrasts (0, y) contribute the sum of p\_e q\_e′ over the pairs with e − e′ = j, and the contrasts (1, y) contribute the negative of the same sum, for every j with τ^j = g γ/g′.

### Lemma 2 (product): proof

Proof. Every level of a design with n₁m runs is mλ + β for exactly one level λ of the n₁-run design and one level β of the m-run design. The levels β are symmetric about zero, so in each column every such pair occurs once, whatever the signs in A. The inner product of two different columns j and j′ is (Aⱼ · Aⱼ′) Σβ² + m (Aⱼ · Lⱼ′ + Lⱼ · Aⱼ′) Σβ + m³ (Lⱼ · Lⱼ′). The first and last terms vanish by orthogonality, and the middle term vanishes because Σβ = 0. ∎

This is the case of a single column in the second factor of the Kronecker construction of Lin, Bingham, Sitter and Tang (2010).

### Lemma 4: proof

Proof. N(s) mutually orthogonal Latin squares give an orthogonal array with s² rows, N(s) + 2 columns and the symbols 0, …, s − 1, in which every ordered pair of symbols occurs exactly once in every two columns. Replace the symbol t by the level 2t − (s − 1). Then every column has sum zero, all columns have the same squared length, and two different columns are orthogonal, because every pair of levels occurs once. Group 2⌊(N(s) + 2)/2⌋ of the columns into pairs (a, b), and replace each pair by the two columns sa + b and −a + sb. In a row where a has the symbol t and b the symbol t′, their entries are 2(st + t′) − (s² − 1) and 2(st′ + (s − 1 − t)) − (s² − 1). As (t, t′) runs through all pairs, each of them runs through the levels for s² runs. The two new columns of a pair have inner product −s a·a + s b·b + (s² − 1) a·b = 0, and columns from different pairs are orthogonal because the old columns are. ∎

This is the construction of Lin, Mukerjee and Tang (2009) with a single Latin column as base. It needs no orthogonal Latin hypercube with s runs, so it also works for s ≡ 2 (mod 4).

### Appendix B: multiples of 4

Multiples of 4. For n ≡ 0 (mod 4) and k = n − 2, R\_p = (N, −1)\_p. That (N, −1)\_p = 1 means that x² + y² = Nz² has a non-zero solution in the p-adic numbers, and by the Hasse–Minkowski theorem this holds for every p exactly when the equation has a non-zero rational solution, since N is positive (Serre 1973, Chapter IV). So R\_p = +1 for every p exactly when the equation of Theorem 1 (a) has a solution. Part 3 of Proposition 5 excludes nothing for these n: there −δ is −N up to squares, which is 3 modulo 8 and so not a 2-adic square, and at an odd prime p where it is a square R\_p = (−1, −1)\_p = +1. So for multiples of 4 Proposition 5 gives exactly the bound of Theorem 1 (a), which has the elementary proof of Section 3.

### Lean files removed on the same day

Commit cf5db55 is the last one that has these files; `git show cf5db55:lean/<file>` prints them.

| File | What it proved | Why it went |
|---|---|---|
| `lean/OLH_nine.lean`, `lean/OLH_sixteen.lean` | Stacking: 32 more runs for a design with at most 9, and at most 16, columns | `lean/OLH_stack.lean` proves the step for every power of two (Lemma 1); `lean/OLH_many.lean` now uses it |
| `lean/Prod48.lean` … `lean/Prod196.lean` (seven files) | Six product designs, checked entry by entry | Lemma 2 is proved in general (`prod_isOLH`), and `lean/mathlib/OLH_multiples.lean` gives every multiple of 16 and of 28 |
| `lean/mathlib/OLH_lemma1.lean`, `lean/mathlib/OLH_lemma1_array.lean` | The general cube lemma (q^d runs), cut from the paper earlier | Not used by the paper; the two small lemmas that `OLH_maximin_converse.lean` took from it moved there |
| `lean/mathlib/OLH_lemma3.lean`, `lean/OLH_lattice.lean` | No congruence obstruction for the equations of Proposition 1, cut from the paper earlier | Not used by the paper |


## 30 November 2026: the main text made shorter

The proofs of Proposition 4 and of Theorems 3 and 5 moved from Sections 4.2 and 4.4 (the distances, now Section 5) to Appendix C, which
is now "Proofs of Theorems 3, 4 and 5" (C.1, C.2, C.3); each theorem is followed by a short "Idea of the
proof" in the main text. The remarks on points on a sphere and on the column space and codes moved to
the end of C.3, the paragraph on borders moved from Section 4.1 to Appendix A, and the example with 16
runs now stands right after the formula for the columns. Three paragraphs and one sentence were cut;
revision 1821 of the manuscript is the last one with them.

### Section 4.1: a necessary condition for Proposition 2

Condition (i) forces every pair of levels ±v to lie in exactly one of the four sequences, as two entries v and −v or as one single entry whose negative stands in the border, or to lie in the border only. Summing (iii) over all s gives a necessary condition: n(n² − 1)/3 = qρ + σ\_a² + σ\_b² + σ\_c² + σ\_d², where the left side is the squared length of a column and σ\_a, …, σ\_d are the sums of the sequences. So one of the ⌊q/2⌋ equations follows from the others.

### Section 4.1: distances between the runs of the designs of Theorem 2

Distances between runs. Every two runs of the designs with 16, 28 and 40 runs are at squared distance 2S or 2S(n − 2)/n, where S = n(n² − 1)/3 is the squared length of a column in the integer scaling. No orthogonal Latin hypercube with n − 2 columns has a larger smallest distance between two runs (Theorem 5, Section 4.4).

For a design of Proposition 1 with the two-row border, condition (i) gives Σa = −r and Σb = u, so every column sums to zero on the first q runs together with the second border run, and on the next q runs together with the first border run. These are the two classes of Theorem 5. For a Latin hypercube with n − 2 columns the average squared distance between two runs is 2S(n − 2)/(n − 1), and the smallest cannot exceed the average (van Dam, Rennen and Husslage 2009). These designs reach the fraction (n − 1)/n of it, which is 15/16, 27/28 and 39/40.

(The two classes are now named in Section 5, and the comparison with the average is in "Relation to
earlier bounds" there.)

### Section 5 (now Section 6), open questions, small run sizes

For 11 and 12 runs, exhaustive computer searches find no design with 9 columns. They are not formally verified and are not among the results of this paper; the programs and a description are in the repository.


## Later on 30 November 2026: an editorial pass, and the distances as Section 5

The distances between runs became a section of their own: Section 4.4 is now Section 5, and the
conjecture and the open questions are Section 6. The numbers of the theorems, propositions, lemmas and
tables did not change.

In the same pass the abstract and the introduction were rewritten, the names of files and programs were
taken out of Sections 1 to 5, and Theorem 1 (a) and Conjecture 1 are now stated with "3(n² − 1) is a sum
of two squares" (`sq_add_sq_of_four_dvd`, `law_iff_sq_add_sq` and `law_iff_even` in
`lean/mathlib/OLH_two_squares.lean`); the prime condition and the equation x² + y² = 3(n² − 1)z² follow
in the theorem as equivalent conditions. Revision 1889 of the manuscript is the last one before the pass.
Most of what went is said elsewhere in the paper. What is no longer in it:

* Section 4.1: "For 40 runs Proposition 2 gives 36 columns and Proposition 1 gives 38. For 32 runs the
  rule of Section 4.2 gives the same 28 columns without a search."
* Section 4.4 (now 5): "For 256 runs the two classes are checked and the distances follow from the
  theorem; for the other seven designs the distances are checked run by run (Appendix D)." Table 3 says
  the same.
* Section 5 (now 6): "If the conjecture is true, Theorem 1 determines exactly which multiples of 4 reach
  n − 2 columns."
* Appendix D: the longer first paragraph, which went through the statements one by one. Table 3 has its
  content.
* References: Owen (1992a, 1992b, 1994), which the text no longer cited.

## 1 December 2026: Proposition 5 and Appendix B

Theorem 1 is now proved in Section 3 with a determinant, Lagrange's four-square theorem and cancellation
by reflections. Proposition 5, the condition from the Hasse invariants of rational quadratic forms, was
then used only for the upper bounds at 33, 35 and 51 runs, and it was taken out of the paper together
with Appendix B. The upper bounds of Table 2 at 33, 35 and 51 runs are now those of Theorem 1 (b):
31, 33 and 49, one more than before. The later appendices were renamed: the proofs of Theorems 3 to 6
are Appendix B, and the formal verification is Appendix C.

In Lean, Proposition 5 (`proposition5`, `hilbert_symbol`), the files `Theorem1/Symbol.lean`,
`Witt.lean`, `HasseMain.lean`, `Hilbert.lean`, `Proposition5.lean` and the five files of the ATLAS
project in `lean/MathlibExt/` are in the repository up to commit `1400225`; so are the evaluations of
R_p for the classes of Theorem 1 (b) (up to commit `36f247b`) and the programs
`programs/upper_bounds/appC_check.py` and `thm2.py`.

The text below is Appendix B of revision 2027 of the manuscript, the last one in which it also proved
Theorem 1 (b).

### Appendix B. Quadratic forms and the proof of Theorem 1 (b)

This appendix states what the invariants of rational quadratic forms say about an orthogonal Latin hypercube (Proposition 5) and derives Theorem 1 (b) from it. Throughout, p is a prime, S = n(n² − 1)/3 is the squared length of a column in the integer scaling, and N = 3(n² − 1). The Hilbert symbol (a, b)_p is +1 if ax² + by² = z² has a non-zero solution in the p-adic numbers, and −1 otherwise; where p is fixed it is written (a, b). The symbol is symmetric, it is multiplicative in each argument, it depends only on the classes of a and b modulo squares, and (a, −a) = 1, so that (a, a) = (a, −1) (Serre 1973, Chapter III). For given n and k put

```latex
\delta = n\,S^{k}, \qquad R_p = (S,-1)_p^{\,k(k-1)/2}\;(S^{k},-n)_p\;(n,-1)_p .
```

**Proposition 5.** Suppose an OLH(n, k) exists.

- If k = n − 1, then δ is the square of a rational number, and R_p = +1 for every prime p.

- If k = n − 2, then R_p = +1 for every prime p.

- If k = n − 3, then R_p = +1 for every prime p for which −δ is a square in the p-adic numbers.

**Proof.** The k columns and the all-ones vector are mutually orthogonal in Q^n, with squared lengths S and n. Let W be the orthogonal complement of their span; its dimension is d = n − 1 − k. So Q^n, with the sum of squares as quadratic form, is the orthogonal sum of a line of length n, k lines of length S, and W. The discriminant and the Hasse invariants of a quadratic space do not depend on the orthogonal basis used to compute them (Serre 1973, Chapter IV). Computed in the standard basis of Q^n, the discriminant is 1 and the Hasse invariant is +1 at every prime. Computed from the decomposition, they give: the discriminant of W is δ up to squares, and the Hasse invariant of W at p is R_p, as is computed below. If d = 0, then W is zero, so δ is a square and R_p = +1. If d = 1, the Hasse invariant of a line is +1. If d = 2, write W with lengths a and b, where ab is δ up to squares; its Hasse invariant is (a, b)_p = (a, −ab)_p, which is +1 when −ab is a p-adic square. ∎

For k ≤ n − 4 the argument gives nothing, because positive definite spaces W of dimension 3 or more exist with every positive discriminant and every choice of Hasse invariants whose product is +1, a condition that the R_p always meet.

**The Hasse invariant of W.** A quadratic space with an orthogonal basis of lengths a₁, …, a_m has the discriminant a₁ ⋯ a_m and the Hasse invariant ε, the product of the symbols (a_i, a_j) over all pairs i, j with i smaller than j. For an orthogonal sum of spaces U and V with discriminants d(U) and d(V), the discriminant is d(U) d(V) and the Hasse invariant is ε(U) ε(V) (d(U), d(V)). Let U be the span of the all-ones vector and the k columns, which have the lengths n, S, …, S. Then d(U) = n S^k = δ and ε(U) = (n, S)^k (S, S)^(k(k−1)/2) = (n, S)^k (S, −1)^(k(k−1)/2). The space Q^n has discriminant 1 and Hasse invariant 1, and it is the orthogonal sum of U and W. So d(W) is δ up to squares, and 1 = ε(U) ε(W) (δ, δ), which gives ε(W) = ε(U) (δ, −1) = (n, S)^k (S, −1)^(k(k−1)/2) (n, −1) (S, −1)^k. Since (S^k, −n) = (S, −1)^k (S, n)^k, this is R_p.

**Reduction.** S = n(n² − 1)/3 = nN/9, so S is nN up to squares. The parities of k and of k(k − 1)/2 depend on n modulo 4, and the rules above give the following values.

- n ≡ 1 (mod 4), k = n − 2. Here k and k(k − 1)/2 are odd, so R_p = (S, −1)(S, −n)(n, −1) = (S, n)(n, −1) = (n, −S) = (n, −nN) = (n, N).

- n ≡ 1 (mod 4), k = n − 3. Here k is even and k(k − 1)/2 is odd, so R_p = (S, −1)(n, −1) = (nS, −1) = (N, −1), and δ is n up to squares.

- n ≡ 3 (mod 4), k = n − 2. Here k is odd and k(k − 1)/2 is even, so R_p = (S, −n)(n, −1) = (nN, −n)(n, −1) = (N, −n)(n, −1).

- n ≡ 3 (mod 4), k = n − 3. Here k and k(k − 1)/2 are even, so R_p = (n, −1), and δ is n up to squares.

- n ≡ 0 (mod 4), k = n − 2. Here k is even and k(k − 1)/2 is odd, so R_p = (S, −1)(n, −1) = (nS, −1) = (N, −1).

- n ≡ 0 (mod 4), k = n − 3. Here k is odd and k(k − 1)/2 is even, so R_p = (S, −n)(n, −1) = (N, −n)(n, −1), and δ is nS, which is N up to squares.

**Local rules.** Let p be odd and let u and v be integers prime to p. Then (u, v)_p = 1, and (u, pv)_p is the Legendre symbol of u modulo p; so if p divides b to an odd power and does not divide a, then (a, b)_p is the Legendre symbol of a. For odd u and v, (u, v)_2 = −1 exactly when u ≡ v ≡ 3 (mod 4), and (u, 2)_2 = −1 exactly when u ≡ 3 or 5 (mod 8). An odd integer is a 2-adic square exactly when it is 1 modulo 8, and an integer prime to an odd p is a p-adic square exactly when it is a square modulo p.

**Proof of Theorem 1 (b).** The values of R_p are those of the reduction above, and the symbols are worked out with the local rules. None of the n in steps 2 to 4 is a square, so step 1 excludes n − 1 columns for them.

(1) By part 1 of Proposition 5, a design with n − 1 columns needs δ to be the square of a rational number. For odd n, S^(n−1) is a square, so δ is a square only if n is. For the factor 3: with n − 1 columns, the columns and the all-ones vector form an orthogonal basis, so for two different runs the sum over the columns of the products of their entries is −S/n = −(n² − 1)/3. This sum is an integer, so 3 does not divide n.

(2) The classes n ≡ 5 and n ≡ 7 (mod 8) are treated in Section 3.

(3) The classes n ≡ 13, 17 and 21 (mod 24) are treated in Section 3.

(4) For n ≡ 3 (mod 4) and k = n − 2, R_p = (N, −n)_p (n, −1)_p. For n ≡ 19 (mod 24), n − 1 = 2a with 3a ≡ 3 (mod 4), so a prime p ≡ 3 (mod 4) divides 3(n − 1) to an odd power. It does not divide n(n + 1), so it divides N to an odd power, and −n ≡ −1 (mod p). So (N, −n)_p is the Legendre symbol of −1 modulo p, which is −1, and (n, −1)_p = 1, and R_p = −1. ∎

**Three more run sizes.** At 33, 35 and 51 runs Proposition 5 excludes n − 2 columns, which Theorem 1 (b) does not: R_p = −1 for p = 3 at 33 and at 51 runs, and for p = 5 at 35 runs. So k*(33) ≤ 30, k*(35) ≤ 32 and k*(51) ≤ 48.

**A numerical check.** The six reductions were compared with the definition of R_p for every n ≢ 2 (mod 4) up to 3,000, both values of k, and every prime that divides 6n(n² − 1) or is at most 13: 39,352 comparisons, no difference. The local evaluations of steps 2, 3 and 4 were confirmed for every n up to 20,000. The program is `appC_check.py`.

## 1 December 2026: Proposition 4 in matrix form, and the first proof of Theorem 3 (a)

The printed proofs of Theorem 3 (a) and (b) now follow the formal ones. Proposition 4 is stated for
marked columns of the kind of Proposition 3 (`proposition4_step`, `proposition4` in `lean/Theorem3.lean`),
and the proof of Theorem 3 (a) compares the columns contrast by contrast, for a primitive element τ.
The statement of the doubling step for arbitrary designs is kept in the paper as the remark "The step
in matrix form" and in Lean as `doubling_matrix_step` and `doubling_matrix` (`lean/Remarks.lean`). Its
printed proof and the proof of Theorem 3 (a) with circulant matrices were taken out; they are below,
from revision 2080 of the manuscript. In that revision τ was any element of K in no proper subfield.

**Doubling.** The second tool makes a design with 2n runs and twice as many columns out of two designs with n runs. Let n be even, and let x be a column of a Latin hypercube with n runs in the integer scaling. A column s with entries ±1 *splits* x if no two runs with the same sign in s have opposite entries in x. Then each sign occurs n/2 times, and the runs with either sign carry one level of each pair ±l. A matrix S with entries ±1 splits a design X with the same number of columns if each column of S splits the corresponding column of X.

**Proposition 4 (doubling).** Let X and Y be orthogonal Latin hypercubes with n runs and k columns, in the integer scaling, and let S and T be n × k matrices with entries ±1 whose columns are mutually orthogonal. Suppose that S splits X, that T splits Y, and that XᵀT = SᵀY. Then

```
X′ =    X + nS     Y - nT
X - nS    -Y - nT
```

is an orthogonal Latin hypercube with 2n runs and 2k columns. Moreover X′ and

```
Y′ =    Y - nT     X + nS          S′ =    S     T          T′ =    T     S
Y + nT    -X + nS                  S    -T                  T    -S
```

satisfy the hypotheses again, so the step can be repeated. The proof, a computation with these blocks, is in Appendix B.

**Proof of Proposition 4.** Write x, y, s and t for corresponding columns of X, Y, S and T. A column of X′ of the first kind has the entries x_i + n s_i and x_i − n s_i, which are x_i + n and x_i − n for every run i, and these are the 2n levels. A column of the second kind has the entries y_i − n t_i and −y_i − n t_i. Because t splits y, the numbers y_i and −y_i over the runs with t_i = 1 are the n levels, and so are those over the runs with t_i = −1, so the entries are again the 2n levels. The matrix X′ᵀX′ has the diagonal blocks 2XᵀX + 2n²SᵀS and 2YᵀY + 2n²TᵀT, which are multiples of the identity, and the off-diagonal block 2n(SᵀY − XᵀT) = 0. So X′ is an orthogonal Latin hypercube.

Replacing (X, Y, S, T) by (Y, X, −T, −S), which satisfy the hypotheses as well, turns X′ into Y′ and S′ into −T′. So Y′ is an orthogonal Latin hypercube too, and it remains to check S′ and the last hypothesis. The columns of S′ are orthogonal because those of S and of T are. Two entries of a column of X′ at runs with the same sign in S′ add up to x_i + x_j ± 2n, to ±(y_i + y_j) ± 2n, to x_i + x_j with s_i = s_j, or to y_i − y_j with i ≠ j. None of these is zero, because the entries of X and Y are smaller than n in absolute value, s splits x, and the entries of y are different. So S′ splits X′. Finally, X′ᵀT′ and S′ᵀY′ both have the blocks 2XᵀT = 2SᵀY and 2nSᵀS in the first row, and −2nTᵀT and 2YᵀS = 2TᵀX in the second. ∎

**Proof of Theorem 3.** (a) By Proposition 3 two things have to be shown. First, the coefficient vectors are mutually orthogonal. Order the non-zero elements of K as the powers of a generator of its multiplicative group. For a non-zero c in K let M_c be the matrix of the map y → cy on these elements: its entry in row y and column g is 1 when y = cg and 0 otherwise. The M_c are circulant permutation matrices, M_c M_c′ = M_cc′, and the transpose of M_c is M_(1/c). Put T = M_τ. Let the rows of the coefficient matrix belong to the contrasts (0, y) and then (1, y), and its columns to the u(g) and then the v(g). By the definition of the columns, its upper half consists of the blocks A = p(T⁻¹) and B = M_(1/γ) q(T⁻¹), and its lower half of −Bᵀ = −M_γ q(T) and Aᵀ = p(T). So the coefficient matrix is the array of Proposition 1 without the border, with circulant blocks of order 2^(m−1) − 1. As in the proof of that proposition, the blocks commute with each other and with their transposes, so the off-diagonal blocks of the Gram matrix vanish and both diagonal blocks are AAᵀ + BBᵀ = p(T⁻¹) p(T) + q(T⁻¹) q(T). By the identity for p and q this is (4^m − 1)/3 times the identity matrix.

For the sign columns take one contrast of each column: in S, χ(1, g γ τ^(h−1)) for u(g) and χ(0, g/γ) for v(g); in T, χ(1, g γ) for ũ(g) and χ(0, g τ^(1−h)/γ) for ṽ(g). The columns of S are different contrasts, so they are mutually orthogonal, and so are those of T. A contrast of a column splits it, because two runs with opposite entries differ in every contrast of the column: an odd number is ±1 ± 2 ± … ± 2^(m₀−1) in only one way.

## 1 December 2026: the proof of Theorem 5 with Jung's theorem

The printed proof of Theorem 5 is now the direct computation with the inner products of the runs that
the formal proof uses (`lean/Theorem5/Bound.lean`, `Converse.lean`). The points u_i and Jung's theorem
are kept in the paper as a remark after the proof, with the bound; the equations of that remark are
numbered (5) to (7), and the equation in the proof of Theorem 6 is (8). The equality case through
Jung's theorem was taken out. It read, in revision 2027 of the manuscript, where (1) to (3) were the
equations that are now (5) to (7):

**Equality.** Suppose that no two runs are at squared distance less than 2kS/n. Then Δ² = 2/s and nρ² = d, so (3) holds with equality: c = 0, and |u_i|² = d/n for every i. Fix i and put g_j = u_i · u_j. For j ≠ i, |u_i − u_j|² ≤ 2/s says g_j ≥ −1/n; and g_j ≤ |u_i| |u_j| = d/n for every j, with equality only when u_j = u_i. The g_j are the entries of the vector u_i, so Σ_j g_j = 0 and Σ_j g_j² = d/n. Hence Σ_j (g_j + 1/n)(d/n − g_j) = 0. No term of this sum is negative, so every g_j is −1/n or d/n. So u_i · u_j = σ_ij/s − 1/n, where σ_ij is 1 when u_i = u_j and 0 otherwise, and (1) becomes

(4)   x_i · x_j = S(δ_ij − σ_ij/s).

The runs with the same point u_i form a class. Since Σ_j u_i · u_j = 0, every class has Σ_j σ_ij = s runs, so there are n − k classes. For a class C, the squared length of the sum of its runs is the sum of x_i · x_j over all i and j in C, which is S(s − s²/s) = 0 by (4). So every column sums to zero on every class.

And after the remarks:

The bound also has a proof without Jung's theorem, of the kind that gives the linear programming bound of Delsarte (1973): with m the smallest squared distance between two runs, the polynomial (t − m)(2S − t) is non-negative at every squared distance t that occurs; it is summed over the pairs of runs, and orthogonality supplies the first two moments of the distances. The formal proof takes this route (Appendix D).
