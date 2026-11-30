# Text taken out of the paper on 29 November 2026

On 29 November 2026 the paper was shortened to five theorems. Revision 1529 of the manuscript is the
last one with the text below, and the numbers of theorems, propositions and sections in it are those
of revision 1529; the map to the current numbers is at the end.

What was cut and why:

* Section 5, "Why we believe it": two facts and a heuristic count. The count is a heuristic, and the
  mean and the count were never formally verified. Lemma 3, which the first fact rests on, is proved in
  Lean and stays in the repository.
* Lemma 1 in its general form (q^d runs for a prime power q). The paper now states only the case of
  cubes of primes, which is all that the growth theorem uses and which is in core Lean (`exists_cube`).
  The general form is still proved in `lean/mathlib/OLH_lemma1.lean`.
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

## Lemma 3 (Lean: `lemma3` in `lean/mathlib/OLH_lemma3.lean`)

Lemma 3 (no congruence obstruction). Let q = 2m + 1 ≥ 5, let v ≥ 1 be odd, and let a be a list of q odd integers that contains v, v + 2, −v and −v − 2. For an arrangement x of a let P_x be the vector (P_x(1), …, P_x(m)). Then the integer combinations of the differences P_x − P_y, over all arrangements x and y of a, are exactly the integer vectors whose entries are divisible by 4 and add up to zero.

Proof. Write x_t = 2k_t + 1. Then P_x(s) = 4 Σ_t k_t k_(t+s) + 2 Σ_t x_t − q, and P_x(1) + … + P_x(m) = ((Σ_t x_t)² − Σ_t x_t²)/2. The sums Σ_t x_t and Σ_t x_t² are the same for all arrangements, so every difference has entries that are divisible by 4 and add up to zero. For the converse let e_1, …, e_m be the unit vectors and let 2 ≤ s ≤ m. Take an arrangement x with −v − 2 and −v at the positions 0 and 1 and with v and v + 2 at the positions s and s + 1. Let x′ be x with the entries at 0 and 1 exchanged, x″ with the entries at s and s + 1 exchanged, and x‴ with both pairs exchanged. The vector D = P_x‴ − P_x′ − P_x″ + P_x is a combination of differences. Every term of P_x is a product of two entries of x, so D keeps only the products of an entry at position 0 or 1 with an entry at position s or s + 1. These four pairs of positions are s, s + 1, s − 1 and s places apart, and for s = m they are m, m, m − 1 and m places apart. With (x_0 − x_1)(x_s − x_(s+1)) = 4 this gives D = 4(2e_s − e_(s−1) − e_(s+1)) for s < m and D = 4(e_m − e_(m−1)) for s = m. The sum of these vectors from s to m is 4(e_s − e_(s−1)), and the vectors 4(e_s − e_(s−1)) with s = 2, …, m span all integer vectors whose entries are divisible by 4 and add up to zero. ∎

## Lemma 1 in its general form (Lean: `lemma1` in `lean/mathlib/OLH_lemma1.lean`)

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
| Section 4.7 (distances) | Section 4.4 |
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
  Both designs are still named in Section 4.4, because they attain the distance bound (`dist_32_28`,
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
