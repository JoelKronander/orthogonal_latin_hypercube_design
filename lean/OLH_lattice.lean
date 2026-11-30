/-!
No congruence obstruction for the equations of Proposition 2 (Lemma 3 of the paper), checked for the
run sizes 16, 28, 40, 52 and 88.

For a list `x` of `q = 2m + 1` integers, `pafs m x` is the vector of the periodic autocorrelations
`P_x(1), ..., P_x(m)`.  Take an arrangement with `-v-2, -v` at the positions 0, 1 and `v, v+2` at the
positions `s, s+1`, and exchange the first pair, the second pair, or both.  `secDiff` is the alternating
sum `P(both) - P(first) - P(second) + P(none)`.  The lemma says that it equals
`4 (2 e_s - e_(s-1) - e_(s+1))` for `2 <= s < m` and `4 (e_m - e_(m-1))` for `s = m`; `expected` is
that vector.  `LatticeOK` states this for every `s`, and that the four arrangements are arrangements
of the given list of values.  Summing from `s` up to `m` gives `4 (e_s - e_(s-1))`, so these vectors
span all integer vectors with entries divisible by 4 and sum zero.

The values are those of the sequence `a` for one border `(u, r)` and the split that gives `a` the
smallest levels: `a = {-r} ∪ ±M_a`.

Core Lean 4 only, checked with Lean 4.24.0.  No `sorry`, no `native_decide`.
-/

namespace OLHLattice

/-- Inner product of two integer lists. -/
def dotL : List Int → List Int → Int
  | a :: l, b :: r => a * b + dotL l r
  | _, _ => 0

/-- The list rotated by `s` places. -/
def rotL (s : Nat) (x : List Int) : List Int := x.drop s ++ x.take s

/-- Periodic autocorrelations at the lags 1, ..., m. -/
def pafs (m : Nat) (x : List Int) : List Int :=
  (List.range m).map (fun i => dotL x (rotL (i + 1) x))

/-- `p0, p1` at the positions 0, 1, then `p2, p3` at the positions `s, s+1`, the other values around them. -/
def arr (p0 p1 p2 p3 : Int) (rest : List Int) (s : Nat) : List Int :=
  [p0, p1] ++ rest.take (s - 2) ++ [p2, p3] ++ rest.drop (s - 2)

/-- `d - b - c + a`, entry by entry. -/
def comb4 : List Int → List Int → List Int → List Int → List Int
  | a :: la, b :: lb, c :: lc, d :: ld => (d - b - c + a) :: comb4 la lb lc ld
  | _, _, _, _ => []

/-- Second difference of the autocorrelation vector for the two exchanges. -/
def secDiff (m : Nat) (v : Int) (rest : List Int) (s : Nat) : List Int :=
  comb4 (pafs m (arr (-v-2) (-v) v (v+2) rest s)) (pafs m (arr (-v) (-v-2) v (v+2) rest s))
        (pafs m (arr (-v-2) (-v) (v+2) v rest s)) (pafs m (arr (-v) (-v-2) (v+2) v rest s))

/-- `4 (2 e_s - e_(s-1) - e_(s+1))` for `s < m`, and `4 (e_m - e_(m-1))` for `s = m` (lags are 1, ..., m). -/
def expected (m s : Nat) : List Int :=
  (List.range m).map (fun i =>
    if i + 1 = s then (if s = m then 4 else 8) else if i + 2 = s then -4 else if i = s then -4 else 0)

/-- The statement of Lemma 3 for one list of values. -/
def LatticeOK (m : Nat) (v : Int) (vals rest : List Int) : Prop :=
  ∀ i, i < m - 1 →
    (arr (-v-2) (-v) v (v+2) rest (i + 2)).Perm vals ∧ (arr (-v) (-v-2) v (v+2) rest (i + 2)).Perm vals ∧
    (arr (-v-2) (-v) (v+2) v rest (i + 2)).Perm vals ∧ (arr (-v) (-v-2) (v+2) v rest (i + 2)).Perm vals ∧
    secDiff m v rest (i + 2) = expected m (i + 2)

/-- 16 runs: border (u, r) = (1, 13), q = 7, m = 3; the values of `a`. -/
def vals16 : List Int := [-13, 3, -3, 5, -5, 7, -7]
def rest16 : List Int := [-13, 7, -7]

theorem lattice_16 : LatticeOK 3 3 vals16 rest16 := by
  unfold LatticeOK; decide +kernel

/-- 28 runs: border (u, r) = (9, 21), q = 13, m = 6; the values of `a`. -/
def vals28 : List Int := [-21, 1, -1, 3, -3, 5, -5, 7, -7, 11, -11, 13, -13]
def rest28 : List Int := [-21, 5, -5, 7, -7, 11, -11, 13, -13]

theorem lattice_28 : LatticeOK 6 1 vals28 rest28 := by
  unfold LatticeOK; decide +kernel

/-- 40 runs: border (u, r) = (15, 29), q = 19, m = 9; the values of `a`. -/
def vals40 : List Int := [-29, 1, -1, 3, -3, 5, -5, 7, -7, 9, -9, 11, -11, 13, -13, 17, -17, 19, -19]
def rest40 : List Int := [-29, 5, -5, 7, -7, 9, -9, 11, -11, 13, -13, 17, -17, 19, -19]

theorem lattice_40 : LatticeOK 9 1 vals40 rest40 := by
  unfold LatticeOK; decide +kernel

/-- 52 runs: border (u, r) = (11, 41), q = 25, m = 12; the values of `a`. -/
def vals52 : List Int := [-41, 1, -1, 3, -3, 5, -5, 7, -7, 9, -9, 13, -13, 15, -15, 17, -17, 19, -19, 21, -21, 23, -23, 25, -25]
def rest52 : List Int := [-41, 5, -5, 7, -7, 9, -9, 13, -13, 15, -15, 17, -17, 19, -19, 21, -21, 23, -23, 25, -25]

theorem lattice_52 : LatticeOK 12 1 vals52 rest52 := by
  unfold LatticeOK; decide +kernel

/-- 88 runs: border (u, r) = (11, 71), q = 43, m = 21; the values of `a`. -/
def vals88 : List Int := [-71, 1, -1, 3, -3, 5, -5, 7, -7, 9, -9, 13, -13, 15, -15, 17, -17, 19, -19, 21, -21, 23, -23, 25, -25, 27, -27, 29, -29, 31, -31, 33, -33, 35, -35, 37, -37, 39, -39, 41, -41, 43, -43]
def rest88 : List Int := [-71, 5, -5, 7, -7, 9, -9, 13, -13, 15, -15, 17, -17, 19, -19, 21, -21, 23, -23, 25, -25, 27, -27, 29, -29, 31, -31, 33, -33, 35, -35, 37, -37, 39, -39, 41, -41, 43, -43]

theorem lattice_88 : LatticeOK 21 1 vals88 rest88 := by
  unfold LatticeOK; decide +kernel

#print axioms lattice_16
#print axioms lattice_28
#print axioms lattice_40
#print axioms lattice_52
#print axioms lattice_88

end OLHLattice
