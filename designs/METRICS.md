# Measures of the designs

Written by `metrics.py`; `python3 metrics.py --check` computes the table again and compares. Every design is
an orthogonal Latin hypercube, so its columns are uncorrelated; the table says how well its runs fill the
space. A name `designs_fc.json n,k` is the design with n runs and k columns of that file.

| Column | Meaning | Good values |
|---|---|---|
| distance | smallest squared Euclidean distance between two runs, divided by the bound 2kS/n of Theorem 5 of the paper | 1 is the most an orthogonal Latin hypercube can have |
| L1 | smallest L1 distance between two runs, divided by the average L1 distance k(n + 1)/3 of a Latin hypercube | at most 1; larger is better |
| MaxPro | maximum projection criterion of Joseph, Gul and Ba (2015), design scaled to the unit cube | smaller is better |
| ratio | MaxPro divided by its median for random Latin hypercubes of the same size (1000 of them up to 64 runs, fewer above); it moves by about 1% with other draws | below 1 is better than random |
| second order | largest absolute correlation between a column and a square or a product of two columns | smaller is better |
| two columns | share of the g × g cells, g = ⌊√n⌋, that hold a run, for two columns: mean and minimum over all pairs of columns | larger is better; 1 means that every cell holds a run |

The distance and L1 columns are exact. The others are computed in floating point and rounded.

| design | runs | columns | distance | L1 | MaxPro | ratio | second order | two columns, mean | two columns, minimum |
|---|---|---|---|---|---|---|---|---|---|
| olh5_2 | 5 | 2 | 0.2500 | 0.500 | 14.4 | 1.11 | 0.845 | 0.75 | 0.75 |
| olh7_3 | 7 | 3 | 0.2500 | 0.500 | 16.24 | 0.95 | 0.949 | 1.00 | 1.00 |
| olh11_8 | 11 | 8 | 0.6000 | 0.688 | 20.22 | 0.83 | 0.931 | 0.85 | 0.56 |
| olh12_8 | 12 | 8 | 0.4458 | 0.663 | 20.35 | 0.77 | 0.770 | 0.88 | 0.67 |
| olh13_8 | 13 | 8 | 0.4554 | 0.643 | 24.59 | 0.87 | 0.703 | 0.91 | 0.78 |
| olh15_10 | 15 | 10 | 0.1071 | 0.375 | 47.6 | 1.56 | 0.646 | 0.90 | 0.78 |
| olh16_14 | 16 | 14 | 1.0000 | 0.895 | 17.79 | 0.61 | 0.555 | 0.76 | 0.62 |
| olh16_14_2 | 16 | 14 | 1.0000 | 0.870 | 19.63 | 0.67 | 0.705 | 0.70 | 0.50 |
| olh16_14_rule | 16 | 14 | 1.0000 | 0.920 | 15.85 | 0.54 | 0.821 | 0.79 | 0.25 |
| olh17_10 | 17 | 10 | 0.0208 | 0.167 | 176.8 | 5.24 | 0.561 | 0.76 | 0.69 |
| designs_fc.json 17,12 | 17 | 12 | 0.5312 | 0.750 | 17.8 | 0.56 | 0.859 | 0.78 | 0.44 |
| olh19_14 | 19 | 14 | 0.0417 | 0.225 | 125 | 3.77 | 0.563 | 0.78 | 0.62 |
| olh20_10 | 20 | 10 | 0.0150 | 0.143 | 271.9 | 7.10 | 0.584 | 0.69 | 0.50 |
| designs_fc.json 20,12 | 20 | 12 | 0.1880 | 0.429 | 48.9 | 1.34 | 0.860 | 0.77 | 0.56 |
| designs_fc.json 21,12 | 21 | 12 | 0.0852 | 0.307 | 79.31 | 2.09 | 0.889 | 0.78 | 0.62 |
| olh23_18 | 23 | 18 | 0.0114 | 0.125 | 389 | 11.13 | 0.644 | 0.86 | 0.75 |
| olh24_18 | 24 | 18 | 0.0417 | 0.240 | 105.4 | 2.93 | 0.598 | 0.85 | 0.62 |
| olh25_18 | 25 | 18 | 0.0481 | 0.231 | 151.8 | 4.06 | 0.723 | 0.66 | 0.56 |
| olh27_22 | 27 | 22 | 0.0082 | 0.107 | 558.5 | 15.47 | 0.533 | 0.71 | 0.60 |
| olh28_26 | 28 | 26 | 1.0000 | 0.919 | 20.91 | 0.60 | 0.475 | 0.76 | 0.56 |
| olh28_26_2 | 28 | 26 | 1.0000 | 0.879 | 25.84 | 0.74 | 0.587 | 0.71 | 0.56 |
| olh29_26 | 29 | 26 | 0.5179 | 0.742 | 39.27 | 1.11 | 0.512 | 0.78 | 0.60 |
| designs_fc.json 31,24 | 31 | 24 | 0.2938 | 0.516 | 43.85 | 1.15 | 0.641 | 0.78 | 0.60 |
| designs_fc.json 32,28 | 32 | 28 | 1.0000 | 0.903 | 21.06 | 0.58 | 0.558 | 0.80 | 0.60 |
| olh32_28_rule | 32 | 28 | 1.0000 | 0.818 | 31.79 | 0.87 | 0.957 | 0.75 | 0.48 |
| designs_fc.json 33,28 | 33 | 28 | 0.5156 | 0.662 | 57.26 | 1.54 | 0.681 | 0.79 | 0.60 |
| designs_fc.json 35,28 | 35 | 28 | 0.3162 | 0.583 | 61.43 | 1.58 | 0.618 | 0.81 | 0.60 |
| designs_fc.json 36,28 | 36 | 28 | 0.0579 | 0.243 | 180.3 | 4.60 | 0.660 | 0.69 | 0.50 |
| designs_fc.json 37,28 | 37 | 28 | 0.0274 | 0.178 | 285.1 | 7.20 | 0.606 | 0.69 | 0.56 |
| designs_fc.json 39,32 | 39 | 32 | 0.2645 | 0.525 | 44.68 | 1.14 | 0.526 | 0.70 | 0.50 |
| designs_fc.json 40,36 | 40 | 36 | 1.0000 | 0.768 | 53.59 | 1.44 | 0.547 | 0.74 | 0.56 |
| olh40_38 | 40 | 38 | 1.0000 | 0.915 | 29.19 | 0.79 | 0.492 | 0.74 | 0.64 |
| olh40_38_2 | 40 | 38 | 1.0000 | 0.930 | 21.95 | 0.59 | 0.494 | 0.74 | 0.58 |
| olh40_38_3 | 40 | 38 | 1.0000 | 0.911 | 25.97 | 0.70 | 0.524 | 0.74 | 0.56 |
| olh40_38_4 | 40 | 38 | 1.0000 | 0.926 | 24.17 | 0.65 | 0.514 | 0.74 | 0.61 |
| olh40_38_5 | 40 | 38 | 1.0000 | 0.918 | 23.28 | 0.63 | 0.559 | 0.74 | 0.61 |
| designs_fc.json 41,36 | 41 | 36 | 0.5125 | 0.750 | 23.9 | 0.63 | 0.558 | 0.75 | 0.58 |
| designs_fc.json 43,36 | 43 | 36 | 0.0032 | 0.068 | 1531 | 39.18 | 0.605 | 0.76 | 0.56 |
| designs_fc.json 44,36 | 44 | 36 | 0.0388 | 0.200 | 277.2 | 7.07 | 0.577 | 0.77 | 0.56 |
| designs_fc.json 45,36 | 45 | 36 | 0.0741 | 0.261 | 193.1 | 4.87 | 0.547 | 0.78 | 0.56 |
| designs_fc.json 47,40 | 47 | 40 | 0.3913 | 0.625 | 54.71 | 1.42 | 0.510 | 0.78 | 0.58 |
| designs_fc.json 48,40 | 48 | 40 | 0.1368 | 0.398 | 69.69 | 1.77 | 0.517 | 0.79 | 0.64 |
| designs_fc.json 49,40 | 49 | 40 | 0.2256 | 0.525 | 42.65 | 1.07 | 0.624 | 0.69 | 0.53 |
| designs_fc.json 51,44 | 51 | 44 | 0.1327 | 0.433 | 59 | 1.53 | 0.546 | 0.69 | 0.55 |
| designs_fc.json 52,48 | 52 | 48 | 0.9632 | 0.877 | 78.72 | 2.07 | 0.541 | 0.69 | 0.53 |
| olh52_50 | 52 | 50 | 1.0000 | 0.905 | 28.68 | 0.77 | 0.437 | 0.71 | 0.59 |
| designs_fc.json 53,44 | 53 | 44 | 0.0678 | 0.236 | 337.1 | 8.56 | 0.554 | 0.70 | 0.55 |
| designs_fc.json 55,48 | 55 | 48 | 0.1161 | 0.402 | 49.23 | 1.27 | 0.492 | 0.72 | 0.55 |
| designs_fc.json 56,52 | 56 | 52 | 1.0000 | 0.889 | 29.28 | 0.77 | 0.530 | 0.73 | 0.53 |
| designs_fc.json 57,52 | 57 | 52 | 0.5089 | 0.750 | 35.41 | 0.93 | 0.548 | 0.75 | 0.59 |
| designs_fc.json 59,48 | 59 | 48 | 0.0466 | 0.200 | 453.7 | 11.36 | 0.489 | 0.74 | 0.57 |
| designs_fc.json 60,52 | 60 | 52 | 0.0208 | 0.148 | 533.7 | 13.68 | 0.512 | 0.74 | 0.57 |
| designs_fc.json 61,52 | 61 | 52 | 0.1165 | 0.302 | 206.7 | 5.31 | 0.554 | 0.76 | 0.61 |
| olh64_60_rule | 64 | 60 | 1.0000 | 0.877 | 30.2 | 0.80 | 0.837 | 0.64 | 0.25 |
| olh128_112_rule | 128 | 112 | 1.0000 | 0.767 | 158.8 | 4.34 | 0.967 | 0.40 | 0.20 |
| olh128_124_rule | 128 | 124 | 1.0000 | 0.907 | 23.48 | 0.66 | 0.816 | 0.69 | 0.34 |
| olh256_254_rule | 256 | 254 | 1.0000 | 0.969 | 23.07 | 0.71 | 0.741 | 0.72 | 0.06 |
| olh512_508_rule | 512 | 508 | 1.0000 | 0.868 | 29.37 | 1.00 | 0.834 | 0.65 | 0.21 |

The 17 designs that attain the bound of Theorem 5 (distance 1) and are better than random Latin hypercubes on MaxPro (ratio below 1): `olh16_14`, `olh16_14_2`, `olh16_14_rule`, `olh28_26`, `olh28_26_2`, `designs_fc.json 32,28`, `olh32_28_rule`, `olh40_38`, `olh40_38_2`, `olh40_38_3`, `olh40_38_4`, `olh40_38_5`, `olh52_50`, `designs_fc.json 56,52`, `olh64_60_rule`, `olh128_124_rule`, `olh256_254_rule`.
