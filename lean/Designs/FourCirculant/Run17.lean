import OLH

/-! 17 runs, 12 columns: four circulant blocks of order 3 in the Goethals–Seidel array, bordered by
5 rows that are constant on each block (scripts `fc2.py`, `border8.py`, `mitm.c` in
`programs/four_circulant`).  Written by `gen_fc_lean.py`.  That it is an orthogonal Latin hypercube is
proved in `Theorem2/Examples2.lean`, through Proposition 2. -/

namespace OLH

set_option maxHeartbeats 0
set_option maxRecDepth 100000

def fc17_0 : List (List Int) := [
  [2, -4, 4, 10, -10, 12, 16, -16, 8, 6, -6, 14],
  [4, 2, -4, -10, 12, 10, -16, 8, 16, -6, 14, 6],
  [-4, 4, 2, 12, 10, -10, 8, 16, -16, 14, 6, -6],
  [-10, 10, -12, 2, -4, 4, -6, 6, 14, 16, -16, -8],
  [10, -12, -10, 4, 2, -4, 6, 14, -6, -16, -8, 16],
  [-12, -10, 10, -4, 4, 2, 14, -6, 6, -8, 16, -16],
  [-16, 16, -8, 6, -6, -14, 2, -4, 4, -10, 10, 12],
  [16, -8, -16, -6, -14, 6, 4, 2, -4, 10, 12, -10],
  [-8, -16, 16, -14, 6, -6, -4, 4, 2, 12, -10, 10],
  [-6, 6, -14, -16, 16, 8, 10, -10, -12, 2, -4, 4],
  [6, -14, -6, 16, 8, -16, -10, -12, 10, 4, 2, -4],
  [-14, -6, 6, 8, -16, 16, -12, 10, -10, -4, 4, 2],
  [-2, -2, -2, -12, -12, -12, -8, -8, -8, -14, -14, -14],
  [12, 12, 12, -2, -2, -2, -14, -14, -14, 8, 8, 8]]

def fc17_1 : List (List Int) := [
  [8, 8, 8, 14, 14, 14, -2, -2, -2, -12, -12, -12],
  [14, 14, 14, -8, -8, -8, 12, 12, 12, -2, -2, -2],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]

def fc17 : List (List Int) := fc17_0 ++ fc17_1

end OLH
