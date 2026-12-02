# Designs

Rows are runs, columns are factors. Entries are in the integer scaling of the paper: the levels of an
n-run design are the integers −(n−1), −(n−3), …, n−1 (twice the centred levels). The file `olh11_8.txt`
and, for odd n, the file `designs_fc.json` have the centred levels −(n−1)/2, …, (n−1)/2 instead.

| File | Contents | Paper |
|---|---|---|
| `olh16_14.txt`, `olh28_26.txt`, `olh29_26.txt`, `olh40_38.txt`, `olh52_50.txt` | The five designs of Theorem 2 (a), from two circulant blocks with a border; those with 16, 28 and 40 runs are grid designs (Section 4.1), found by `programs/two_circulant/grid_family.c` | Theorem 2, Appendix A |
| `olh15_10.txt`, `olh17_10.txt`, `olh19_14.txt`, `olh20_10.txt`, `olh23_18.txt`, `olh24_18.txt`, `olh25_18.txt`, `olh27_22.txt` | The eight further designs from two circulant blocks | Section 4.1, Table 2 |
| `olh16_14_2.txt`, `olh28_26_2.txt`, `olh40_38_2.txt` to `olh40_38_5.txt` | One more design with 16 runs, one more with 28 runs and four more with 40 runs, found earlier by search over all designs of Proposition 1; they are not grid designs | Appendix A |
| `designs_fc.json` | The 27 designs from four circulant blocks with a border, 17 to 61 runs, one on each line: the two designs of Theorem 2 (b) (52 runs and 48 columns, 56 and 52) and the twenty-five further designs. For each design: `n`, `k`, `block_order`, `border_rows`, `sequences`, `border`, `rows` | Theorem 2, Section 4.1, Appendix A, Table 2 |
| `sequences.txt` | The sequences and the borders of the designs from circulant blocks, in the notation of Propositions 1 and 2. The paper prints those of Theorem 2 | Section 4.1, Appendix A |
| `olh16_14_rule.txt`, `olh256_254_rule.txt` | The designs of Theorem 3 (a) for 16 and 256 runs (output of `programs/rule/rule.py 4` and `8`) | Section 4.2 |
| `olh32_28_rule.txt`, `olh128_112_rule.txt`, `olh512_508_rule.txt` | The designs of Theorem 3 (b) for 32, 128 and 512 runs (output of `programs/rule/rule_plus.py 2 1`, `2 3` and `3 1`) | Section 4.2, Table 2 |
| `olh128_124_rule.txt` | 128 runs, 124 columns (n − 4), attaining the Theorem 5 maximin bound `[1354328, 1398016]`; from the weighted complementary triple T(7) in `programs/rule/pow2_records.py` | Section 4.2 |
| `olh64_60_rule.txt` | 64 runs, 60 columns, from the variant of the rule (output of `programs/rule/cito.py 6 3000`) | Section 4.2 |
| `olh11_8.txt` | 11 runs, 8 columns | Appendix A |
| `olh12_8.txt` | 12 runs, 8 columns: the design `d12` of `lean/Table2/Small.lean` | Section 6 |

## Checking

```sh
python3 check_designs.py
```

needs Python 3 only and takes a few seconds. With exact integer arithmetic it checks that

1. every design satisfies the definition of Section 2: every column is a rearrangement of the n levels,
   and every two different columns have inner product 0;
2. every design from circulant blocks is the array of Proposition 1 or 2 for its sequences and its
   border in `sequences.txt`;
3. every row of Table 2 of the paper with an entry in the column "Our designs" has a design with these
   numbers of runs and columns here.

`designs.py` reads the files; the programs in `../programs` use it.

The designs are not tables in the Lean files. Lean proves the theorems: for the seven designs of
Theorem 2 it evaluates the conditions of Propositions 1 and 2 on the sequences of `sequences.txt`
(`lean/Theorem2/Examples.lean`), and the designs of Theorem 3 are proved for every run size there.
What the paper says about single designs beyond the definition is checked by programs in
`../programs`: the distances between runs (`distances/distances.py`), the second-order correlations
(`second_order/second_order.py`) and the designs with a square number of runs (`growth/couple.py`).
