"""The steps of the proof of Theorem 5 (Section 4.4 of the paper), checked on every design of ../../designs.

    python3 jung.py

Integer scaling; S = n(n^2 - 1)/3.  W is the space of the vectors orthogonal to all columns and w_i is the
projection of the i-th unit vector onto W, so  w_i . w_j = delta_ij - x_i . x_j / S.  The script works with the
integer matrix  S H = S I - X X^T  (H has the entries w_i . w_j) and checks, for every design with k <= n - 2:

    (a) H is a projection of rank n - k that fixes the all-ones vector;
    (b) |x_i - x_j|^2 = S (2 - |w_i - w_j|^2)                               (formula (2) of the proof);
    (c) sum_i |w_i - e/n|^2 = n - k - 1;
    (d) the largest |w_i - w_j|^2 is at least 2 (n - k)/n                   (what Jung's theorem gives);
    (e) when the bound is attained: every w_i . w_j is 0 or (n - k)/n, the runs with the same w_i form
        n - k classes of n/(n - k) runs, and every column sums to zero on every class.

Jung's theorem itself is not checked here.  Exact arithmetic (Python integers and fractions).
"""
import os, sys
from fractions import Fraction
import numpy as np

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from distances import all_designs, to_int_scaling

if __name__ == '__main__':
    seen = attained = 0
    for name, rows in all_designs():
        X = to_int_scaling(rows).astype(object); n, k = X.shape
        if k > n - 2: continue
        S = n * (n * n - 1) // 3
        G = X.dot(X.T); SH = S * np.eye(n, dtype=object) - G
        assert (X.T.dot(X) == S * np.eye(k, dtype=object)).all(), name
        # (a)
        assert (SH.dot(SH) == S * SH).all() and (SH.sum(axis=1) == S).all() and np.trace(SH) == S * (n - k), name
        # (b): S |w_i - w_j|^2 = SH_ii + SH_jj - 2 SH_ij
        dg = np.diag(G); dh = np.diag(SH)
        E = dg[:, None] + dg[None, :] - 2 * G                     # squared distances between runs
        Wd = dh[:, None] + dh[None, :] - 2 * SH                   # S times squared distances between the w_i
        off = ~np.eye(n, dtype=bool)
        assert (E[off] == (2 * S - Wd)[off]).all(), name
        # (c): sum |w_i - e/n|^2 = sum |w_i|^2 - 1
        assert Fraction(int(np.trace(SH)), S) - 1 == n - k - 1, name
        # (d)
        delta2 = Fraction(int(Wd[off].max()), S)
        assert delta2 >= Fraction(2 * (n - k), n), name
        seen += 1
        if delta2 == Fraction(2 * (n - k), n):
            # (e)
            assert (n - k) * S % n == 0 and n % (n - k) == 0, name
            v = (n - k) * S // n; s = n // (n - k)
            assert all(int(x) in (0, v) for x in SH.flatten()), name
            lab = {}
            for i in range(n): lab.setdefault(tuple(SH[i]), []).append(i)
            assert len(lab) == n - k and all(len(c) == s for c in lab.values()), name
            assert all((X[c].sum(axis=0) == 0).all() for c in lab.values()), name
            attained += 1
            print(f"{name}: {n} x {k}, bound attained, {n - k} classes of {s} runs")
    print(f"{seen} designs with k <= n - 2 checked, {attained} attain the bound; all steps hold")
