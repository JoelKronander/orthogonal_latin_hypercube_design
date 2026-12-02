# Designs

Rows are runs, columns are factors. Entries are in the integer scaling of the paper: the levels of an
n-run design are the odd or even integers −(n−1), −(n−3), …, n−1 (twice the centred levels). The files
`olh11_8.txt` and, for odd n, `designs_fc.json` use the centred levels −(n−1)/2, …, (n−1)/2 instead.

| File | Contents | Paper |
|---|---|---|
| `olh11_8.txt` | 11 runs, 8 columns | Appendix A |
| `olh12_8.txt` | 12 runs, 8 columns, in the integer scaling; the design `d12` of `lean/OLH.lean` | Table 3 (the bound 8 ≤ k\*(12)) |
| `designs_many.txt` | The designs from two circulant blocks with a border (15 to 29 runs, among them 16 × 14, 28 × 26 and 29 × 26) and the cyclic designs (up to 63 runs), which the paper no longer describes | Section 4.1, Appendix A |
| `olh40_38.txt`, `olh40_38_2.txt` to `olh40_38_4.txt` | Four designs with 40 runs and 38 columns | Section 4.1 |
| `olh52_50.txt` | Design with 52 runs and 50 columns (two circulant blocks of order 25 with a border) | Section 4.1 |
| `designs_fc.json` | The 29 designs from four circulant blocks with a border, 17 to 61 runs: sequences, border and full design | Section 4.1, Appendix A |
| `olh16_14_rule.txt`, `olh256_254_rule.txt` | The designs of Theorem 3 for 16 and 256 runs (output of `programs/rule/rule.py`) | Section 4.2 |
| `olh64_60_rule.txt` | 64 runs, 60 columns, from the complex variant of the rule (output of `programs/rule/cito.py 6`) | Section 4.2 |
| `olh32_28_rule.txt`, `olh128_112_rule.txt`, `olh512_508_rule.txt` | 32 runs and 28 columns, 128 and 112, 512 and 508: the rule with one or three doubling steps (output of `programs/rule/rule_plus.py 2 1`, `2 3` and `3 1`) | Theorem 3 (b), Section 4.2 |
| `sequences.txt` | The sequences and borders of all designs from two and from four circulant blocks, in the notation of Propositions 1 and 2. The paper prints only those of Theorem 2 | Section 4.1, Appendix A |
| `all_designs.json` | Every design that the cyclic and the two-circulant searches kept, by "n,k"; input of `gen_many.py` and `gen_prod.py` | |

`python3 check_designs.py` checks all of them with exact integer arithmetic: every column is a
rearrangement of the levels and every two columns are orthogonal. For `designs_fc.json` it also rebuilds
each design from its sequences and border by the formulas of Section 4.1 and compares.
