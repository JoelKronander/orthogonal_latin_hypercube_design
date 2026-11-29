import FC49_p0
import FC49_p1
import FC49_p2
import FC49_p3

/-! The 49-run design with 40 columns is an orthogonal Latin hypercube. -/

namespace OLH

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem fc49_cols : ∀ j, j < 40 → (col fc49 j).Perm (levels 49)
  | 0, _ => fc49_c0
  | 1, _ => fc49_c1
  | 2, _ => fc49_c2
  | 3, _ => fc49_c3
  | 4, _ => fc49_c4
  | 5, _ => fc49_c5
  | 6, _ => fc49_c6
  | 7, _ => fc49_c7
  | 8, _ => fc49_c8
  | 9, _ => fc49_c9
  | 10, _ => fc49_c10
  | 11, _ => fc49_c11
  | 12, _ => fc49_c12
  | 13, _ => fc49_c13
  | 14, _ => fc49_c14
  | 15, _ => fc49_c15
  | 16, _ => fc49_c16
  | 17, _ => fc49_c17
  | 18, _ => fc49_c18
  | 19, _ => fc49_c19
  | 20, _ => fc49_c20
  | 21, _ => fc49_c21
  | 22, _ => fc49_c22
  | 23, _ => fc49_c23
  | 24, _ => fc49_c24
  | 25, _ => fc49_c25
  | 26, _ => fc49_c26
  | 27, _ => fc49_c27
  | 28, _ => fc49_c28
  | 29, _ => fc49_c29
  | 30, _ => fc49_c30
  | 31, _ => fc49_c31
  | 32, _ => fc49_c32
  | 33, _ => fc49_c33
  | 34, _ => fc49_c34
  | 35, _ => fc49_c35
  | 36, _ => fc49_c36
  | 37, _ => fc49_c37
  | 38, _ => fc49_c38
  | 39, _ => fc49_c39
  | j + 40, h => absurd h (by omega)
theorem fc49_orth : ∀ i, i < 40 → ∀ j, j < 40 → i ≠ j → dot (col fc49 i) (col fc49 j) = 0
  | 0, _ => orth_of_rowOK fc49 0 40 fc49_rows fc49_g0
  | 1, _ => orth_of_rowOK fc49 1 40 fc49_rows fc49_g1
  | 2, _ => orth_of_rowOK fc49 2 40 fc49_rows fc49_g2
  | 3, _ => orth_of_rowOK fc49 3 40 fc49_rows fc49_g3
  | 4, _ => orth_of_rowOK fc49 4 40 fc49_rows fc49_g4
  | 5, _ => orth_of_rowOK fc49 5 40 fc49_rows fc49_g5
  | 6, _ => orth_of_rowOK fc49 6 40 fc49_rows fc49_g6
  | 7, _ => orth_of_rowOK fc49 7 40 fc49_rows fc49_g7
  | 8, _ => orth_of_rowOK fc49 8 40 fc49_rows fc49_g8
  | 9, _ => orth_of_rowOK fc49 9 40 fc49_rows fc49_g9
  | 10, _ => orth_of_rowOK fc49 10 40 fc49_rows fc49_g10
  | 11, _ => orth_of_rowOK fc49 11 40 fc49_rows fc49_g11
  | 12, _ => orth_of_rowOK fc49 12 40 fc49_rows fc49_g12
  | 13, _ => orth_of_rowOK fc49 13 40 fc49_rows fc49_g13
  | 14, _ => orth_of_rowOK fc49 14 40 fc49_rows fc49_g14
  | 15, _ => orth_of_rowOK fc49 15 40 fc49_rows fc49_g15
  | 16, _ => orth_of_rowOK fc49 16 40 fc49_rows fc49_g16
  | 17, _ => orth_of_rowOK fc49 17 40 fc49_rows fc49_g17
  | 18, _ => orth_of_rowOK fc49 18 40 fc49_rows fc49_g18
  | 19, _ => orth_of_rowOK fc49 19 40 fc49_rows fc49_g19
  | 20, _ => orth_of_rowOK fc49 20 40 fc49_rows fc49_g20
  | 21, _ => orth_of_rowOK fc49 21 40 fc49_rows fc49_g21
  | 22, _ => orth_of_rowOK fc49 22 40 fc49_rows fc49_g22
  | 23, _ => orth_of_rowOK fc49 23 40 fc49_rows fc49_g23
  | 24, _ => orth_of_rowOK fc49 24 40 fc49_rows fc49_g24
  | 25, _ => orth_of_rowOK fc49 25 40 fc49_rows fc49_g25
  | 26, _ => orth_of_rowOK fc49 26 40 fc49_rows fc49_g26
  | 27, _ => orth_of_rowOK fc49 27 40 fc49_rows fc49_g27
  | 28, _ => orth_of_rowOK fc49 28 40 fc49_rows fc49_g28
  | 29, _ => orth_of_rowOK fc49 29 40 fc49_rows fc49_g29
  | 30, _ => orth_of_rowOK fc49 30 40 fc49_rows fc49_g30
  | 31, _ => orth_of_rowOK fc49 31 40 fc49_rows fc49_g31
  | 32, _ => orth_of_rowOK fc49 32 40 fc49_rows fc49_g32
  | 33, _ => orth_of_rowOK fc49 33 40 fc49_rows fc49_g33
  | 34, _ => orth_of_rowOK fc49 34 40 fc49_rows fc49_g34
  | 35, _ => orth_of_rowOK fc49 35 40 fc49_rows fc49_g35
  | 36, _ => orth_of_rowOK fc49 36 40 fc49_rows fc49_g36
  | 37, _ => orth_of_rowOK fc49 37 40 fc49_rows fc49_g37
  | 38, _ => orth_of_rowOK fc49 38 40 fc49_rows fc49_g38
  | 39, _ => orth_of_rowOK fc49 39 40 fc49_rows fc49_g39
  | i + 40, h => absurd h (by omega)
theorem olh_49_40 : IsOLH 49 40 fc49 := ⟨fc49_len, fc49_rows, fc49_cols, fc49_orth⟩

end OLH
