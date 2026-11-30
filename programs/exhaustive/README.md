# The exhaustive searches for 11 and 12 runs

The paper proves 8 ≤ k\*(11) ≤ 9 and 8 ≤ k\*(12) ≤ 9 (`kstar_11_bounds` and `kstar_12_bounds`
in `lean/mathlib/OLH_small.lean`). The searches described here find no design with 9 columns
for 11 or for 12 runs, so they give k\*(11) = k\*(12) = 8. They are computations and are not
formally verified, and they are not among the results of the paper. This text was Appendix B
of the paper until 29 November 2026.

**Normal form.** Reorder the runs so that the first column is sorted, and take every other
column up to sign. Let E be the set of columns that are orthogonal to the sorted column, one
from each pair ±c. E has 210,240 elements for 11 runs and 2,149,332 for 12 runs. A design with
k columns in normal form is the sorted column together with k − 1 mutually orthogonal elements
of E. A design with 8 columns has at most 16 normal forms, one for each choice of the first
column and of its sign.

**The search.** E is put in a fixed order. For each v in E the program lists the later elements
of E that are orthogonal to v, and enumerates all sets of mutually orthogonal columns among
them. This finds every design in normal form once.

**11 runs.** No design has 9 columns. There are 912 designs with 8 columns in normal form. They
fall into 57 classes under reordering of runs, reordering of columns and negation of columns,
each with 16 normal forms. Two programs, written independently in C (`exh.c`) and in Rust,
were each run to completion and give the same counts and the same list
of 912 designs.

**12 runs.** No design has 9 columns. There are 688 designs with 8 columns in normal form, in
44 classes, of which 42 have 16 normal forms and 2 have 8. The Rust program was run to
completion twice. One run goes through all 2,149,332 first elements v, in 21.0 core-hours. The
other uses a reduction by the classes of pairs of columns, which leaves 537,614 first elements,
and takes 5.8 core-hours. Both give the same 688 designs and none with 9 columns. The C program
was not run to completion for 12 runs. It confirms the size of E, it reproduces the counts of
the Rust program on the first 2,048 elements v, and, started from each of the 427 elements v
that occur in the 688 designs, it finds exactly these designs.

**Controls.** Both programs reproduce the maxima 3, 4 and 5 for 7, 8 and 9 runs (Prescott 2009;
Evangelaras 2016). The numbers of classes of designs with two columns come out as 23, 125, 845,
52,654 and 537,614 for 7, 8, 9, 11 and 12 runs. Table IV of Evangelaras (2016) has 23, 124,
844, 52,640 and 537,556. A third program, `classes2.py`, which goes through all orders of the
second column, gives 23, 125 and 845 for 7, 8 and 9 runs as well. We do not know the reason for
the difference; it does not affect any maximum. In each of the 912 designs with 11 runs no run
has more than three entries at the centre level, so none of them has a run at the centre. This
agrees with Evangelaras (2016), whose search for 11 runs listed the designs with a run at the
centre and found none with 8 columns.

**Files.** `exh.c`: the C program. `exh_ord.c`, `listcheck.py`: cross-checks of the Rust
program in its own vertex order, and of its list of designs. `classes2.py`: the classes of
designs with two columns by brute force. The Rust program and its logs are no longer in the
repository; they are in its history up to commit 43dee8f.

**Two facts that narrow the question for 11 runs** (checked numerically, not in Lean). For a
prime number p of runs, the columns in centred levels and the all-ones vector are mutually
orthogonal with squared lengths divisible by p, so the matrix [X | 1] has rank at most
(p − 1)/2 modulo p. And a design with 11 runs and 9 columns would have all its columns
orthogonal to an integer vector b with squared length 10 and entry sum 0, which up to order
and sign is (2, −2, 1, −1, 0, …), (2, 1, 1, −1, −1, −1, −1, 0, …) or
(1, 1, 1, 1, 1, −1, −1, −1, −1, −1, 0).
