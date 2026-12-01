import OLH

/-! 20 runs, 12 columns: four circulant blocks of order 3 in the Goethals–Seidel array, bordered by
8 rows that are constant on each block (scripts `fc2.py`, `border8.py`, `mitm.c` in
`programs/four_circulant`).  Written by `gen_fc_lean.py`.  That it is an orthogonal Latin hypercube is
proved in `Theorem2/Examples2.lean`, through Proposition 2. -/

namespace OLH

set_option maxHeartbeats 0
set_option maxRecDepth 100000

def fc20_0 : List (List Int) := [
  [5, 1, 9, -17, 17, 15, -19, 19, 11, -7, 7, 13],
  [9, 5, 1, 17, 15, -17, 19, 11, -19, 7, 13, -7],
  [1, 9, 5, 15, -17, 17, 11, -19, 19, 13, -7, 7],
  [17, -17, -15, 5, 1, 9, 7, -7, 13, -19, 19, -11],
  [-17, -15, 17, 9, 5, 1, -7, 13, 7, 19, -11, -19],
  [-15, 17, -17, 1, 9, 5, 13, 7, -7, -11, -19, 19],
  [19, -19, -11, -7, 7, -13, 5, 1, 9, 17, -17, 15],
  [-19, -11, 19, 7, -13, -7, 9, 5, 1, -17, 15, 17],
  [-11, 19, -19, -13, -7, 7, 1, 9, 5, 15, 17, -17],
  [7, -7, -13, 19, -19, 11, -17, 17, -15, 5, 1, 9],
  [-7, -13, 7, -19, 11, 19, 17, -15, -17, 9, 5, 1],
  [-13, 7, -7, 11, 19, -19, -15, -17, 17, 1, 9, 5],
  [-5, -5, -5, -15, -15, -15, -11, -11, -11, -13, -13, -13],
  [11, 11, 11, 13, 13, 13, -5, -5, -5, -15, -15, -15]]

def fc20_1 : List (List Int) := [
  [13, 13, 13, -11, -11, -11, 15, 15, 15, -5, -5, -5],
  [15, 15, 15, -5, -5, -5, -13, -13, -13, 11, 11, 11],
  [-1, -1, -1, 3, 3, 3, -3, -3, -3, -9, -9, -9],
  [-9, -9, -9, -3, -3, -3, 3, 3, 3, -1, -1, -1],
  [3, 3, 3, -9, -9, -9, -1, -1, -1, -3, -3, -3],
  [-3, -3, -3, -1, -1, -1, -9, -9, -9, 3, 3, 3]]

def fc20 : List (List Int) := fc20_0 ++ fc20_1

end OLH
