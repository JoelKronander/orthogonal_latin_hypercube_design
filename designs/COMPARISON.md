# Our designs against other Latin hypercubes

Written by `../programs/compare/compare.py`; `--check` computes the tables again and compares. The columns
are those of [`METRICS.md`](METRICS.md), and "correlation" is the largest absolute correlation between two
columns, which is 0 for an orthogonal design.

## Against Latin hypercubes optimised for space filling, same runs and columns

`ours` are the designs of this folder. `maxpro` is a Latin hypercube optimised for the MaxPro criterion of
Joseph, Gul and Ba (2015) by simulated annealing, and `maximin` one optimised for the criterion φ_p of Morris
and Mitchell (1995), the best of four runs with p = 15, 30, 60 and 100. Both are our own implementations,
with 3 million moves a run, so better designs may exist, and neither is the output of the R package MaxPro.
On three cases small enough to list all Latin hypercubes (6 × 2, 5 × 3, 7 × 2) the MaxPro search finds the
optimum. `scipy` is the Latin hypercube of
`scipy.stats.qmc.LatinHypercube` with `optimization='random-cd'`. The files of these designs are in
`../programs/compare`.

| design | runs | columns | distance | L1 | MaxPro | ratio | correlation | second order | two columns, mean | two columns, minimum |
|---|---|---|---|---|---|---|---|---|---|---|
| ours: `olh16_14` | 16 | 14 | 1.0000 | 0.895 | 17.79 | 0.61 | 0.000 | 0.555 | 0.76 | 0.62 |
| ours: `olh16_14_2` | 16 | 14 | 1.0000 | 0.870 | 19.63 | 0.67 | 0.000 | 0.705 | 0.70 | 0.50 |
| ours: `olh16_14_rule` | 16 | 14 | 1.0000 | 0.895 | 17.55 | 0.60 | 0.000 | 0.759 | 0.79 | 0.25 |
| maxpro | 16 | 14 | 0.6034 | 0.845 | 13.62 | 0.47 | 0.350 | 0.731 | 0.76 | 0.56 |
| maximin | 16 | 14 | 1.0118 | 0.857 | 19.55 | 0.67 | 0.162 | 0.693 | 0.74 | 0.50 |
| scipy | 16 | 14 | 0.6269 | 0.807 | 17.11 | 0.59 | 0.418 | 0.704 | 0.75 | 0.56 |
| random Latin hypercube (median of 200) | 16 | 14 | 0.3908 | 0.592 | 29.77 | 1.02 | 0.641 | 0.763 | 0.73 | 0.50 |
| ours: `olh28_26` | 28 | 26 | 1.0000 | 0.919 | 20.91 | 0.60 | 0.000 | 0.475 | 0.76 | 0.56 |
| ours: `olh28_26_2` | 28 | 26 | 1.0000 | 0.879 | 25.84 | 0.74 | 0.000 | 0.587 | 0.71 | 0.56 |
| maxpro | 28 | 26 | 0.7289 | 0.879 | 15.57 | 0.44 | 0.356 | 0.647 | 0.77 | 0.60 |
| maximin | 28 | 26 | 1.0074 | 0.875 | 24.02 | 0.69 | 0.087 | 0.605 | 0.76 | 0.56 |
| scipy | 28 | 26 | 0.7418 | 0.828 | 23.42 | 0.67 | 0.321 | 0.673 | 0.75 | 0.56 |
| random Latin hypercube (median of 200) | 28 | 26 | 0.4533 | 0.637 | 35.26 | 1.01 | 0.569 | 0.665 | 0.75 | 0.56 |
| ours: `olh40_38` | 40 | 38 | 1.0000 | 0.915 | 29.19 | 0.79 | 0.000 | 0.492 | 0.74 | 0.64 |
| ours: `olh40_38_2` | 40 | 38 | 1.0000 | 0.930 | 21.95 | 0.59 | 0.000 | 0.494 | 0.74 | 0.58 |
| maxpro | 40 | 38 | 0.6816 | 0.861 | 16.57 | 0.45 | 0.516 | 0.616 | 0.75 | 0.58 |
| maximin | 40 | 38 | 1.0030 | 0.888 | 28.13 | 0.76 | 0.078 | 0.612 | 0.74 | 0.56 |
| scipy | 40 | 38 | 0.6621 | 0.809 | 25.86 | 0.70 | 0.454 | 0.599 | 0.74 | 0.58 |
| random Latin hypercube (median of 200) | 40 | 38 | 0.5015 | 0.674 | 36.4 | 0.98 | 0.506 | 0.602 | 0.73 | 0.56 |
| ours: `olh52_50` | 52 | 50 | 1.0000 | 0.905 | 28.68 | 0.77 | 0.000 | 0.437 | 0.71 | 0.59 |
| maxpro | 52 | 50 | 0.7106 | 0.873 | 17.38 | 0.47 | 0.406 | 0.588 | 0.72 | 0.57 |
| maximin | 52 | 50 | 1.0030 | 0.898 | 28.36 | 0.76 | 0.089 | 0.514 | 0.71 | 0.57 |
| scipy | 52 | 50 | 0.6582 | 0.744 | 29.27 | 0.79 | 0.375 | 0.548 | 0.71 | 0.55 |
| random Latin hypercube (median of 200) | 52 | 50 | 0.5337 | 0.694 | 37.51 | 1.01 | 0.466 | 0.562 | 0.71 | 0.55 |

## Against the orthogonal Latin hypercube of Sun, Liu and Lin (2009), same runs

Their design has 2^(c+1) runs and 2^c columns and contains the negative of each of its runs, so no column
is correlated with a second-order term. It is built here by their recursion (`sun_liu_lin` in
`programs/compare/compare.py`). Ours have n − 2 or n − 4 columns.

| design | runs | columns | distance | L1 | MaxPro | ratio | correlation | second order | two columns, mean | two columns, minimum |
|---|---|---|---|---|---|---|---|---|---|---|
| Sun, Liu and Lin (2009) | 16 | 8 | 1.0000 | 0.794 | 31.12 | 0.91 | 0.000 | 0.000 | 0.46 | 0.25 |
| ours: `olh16_14_rule` | 16 | 14 | 1.0000 | 0.895 | 17.55 | 0.60 | 0.000 | 0.759 | 0.79 | 0.25 |
| Sun, Liu and Lin (2009) | 32 | 16 | 1.0000 | 0.773 | 70.23 | 1.54 | 0.000 | 0.000 | 0.60 | 0.48 |
| ours: `olh32_28_rule` | 32 | 28 | 1.0000 | 0.818 | 31.79 | 0.87 | 0.000 | 0.957 | 0.75 | 0.48 |
| Sun, Liu and Lin (2009) | 64 | 32 | 1.0000 | 0.762 | 152.9 | 3.16 | 0.000 | 0.000 | 0.24 | 0.12 |
| ours: `olh64_60_rule` | 64 | 60 | 1.0000 | 0.877 | 30.2 | 0.80 | 0.000 | 0.837 | 0.64 | 0.25 |
| Sun, Liu and Lin (2009) | 128 | 64 | 1.0000 | 0.756 | 322.6 | 7.13 | 0.000 | 0.000 | 0.35 | 0.20 |
| ours: `olh128_124_rule` | 128 | 124 | 1.0000 | 0.907 | 23.48 | 0.66 | 0.000 | 0.816 | 0.69 | 0.34 |
| Sun, Liu and Lin (2009) | 256 | 128 | 1.0000 | 0.753 | 666.4 | 16.85 | 0.000 | 0.000 | 0.12 | 0.06 |
| ours: `olh256_254_rule` | 256 | 254 | 1.0000 | 0.971 | 22.61 | 0.70 | 0.000 | 0.739 | 0.72 | 0.06 |
| Sun, Liu and Lin (2009) | 512 | 256 | 1.0000 | 0.751 | 1358 | 39.04 | 0.000 | 0.000 | 0.21 | 0.07 |
| ours: `olh512_508_rule` | 512 | 508 | 1.0000 | 0.868 | 29.37 | 1.00 | 0.000 | 0.834 | 0.65 | 0.21 |
