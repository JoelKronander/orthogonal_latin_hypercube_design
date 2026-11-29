import FC43_p0
import FC43_p1
import FC43_p2
import FC43_p3

/-! The 43-run design with 36 columns is an orthogonal Latin hypercube. -/

namespace OLH

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem fc43_cols : ∀ j, j < 36 → (col fc43 j).Perm (levels 43)
  | 0, _ => fc43_c0
  | 1, _ => fc43_c1
  | 2, _ => fc43_c2
  | 3, _ => fc43_c3
  | 4, _ => fc43_c4
  | 5, _ => fc43_c5
  | 6, _ => fc43_c6
  | 7, _ => fc43_c7
  | 8, _ => fc43_c8
  | 9, _ => fc43_c9
  | 10, _ => fc43_c10
  | 11, _ => fc43_c11
  | 12, _ => fc43_c12
  | 13, _ => fc43_c13
  | 14, _ => fc43_c14
  | 15, _ => fc43_c15
  | 16, _ => fc43_c16
  | 17, _ => fc43_c17
  | 18, _ => fc43_c18
  | 19, _ => fc43_c19
  | 20, _ => fc43_c20
  | 21, _ => fc43_c21
  | 22, _ => fc43_c22
  | 23, _ => fc43_c23
  | 24, _ => fc43_c24
  | 25, _ => fc43_c25
  | 26, _ => fc43_c26
  | 27, _ => fc43_c27
  | 28, _ => fc43_c28
  | 29, _ => fc43_c29
  | 30, _ => fc43_c30
  | 31, _ => fc43_c31
  | 32, _ => fc43_c32
  | 33, _ => fc43_c33
  | 34, _ => fc43_c34
  | 35, _ => fc43_c35
  | j + 36, h => absurd h (by omega)
theorem fc43_orth : ∀ i, i < 36 → ∀ j, j < 36 → i ≠ j → dot (col fc43 i) (col fc43 j) = 0
  | 0, _ => orth_of_rowOK fc43 0 36 fc43_rows fc43_g0
  | 1, _ => orth_of_rowOK fc43 1 36 fc43_rows fc43_g1
  | 2, _ => orth_of_rowOK fc43 2 36 fc43_rows fc43_g2
  | 3, _ => orth_of_rowOK fc43 3 36 fc43_rows fc43_g3
  | 4, _ => orth_of_rowOK fc43 4 36 fc43_rows fc43_g4
  | 5, _ => orth_of_rowOK fc43 5 36 fc43_rows fc43_g5
  | 6, _ => orth_of_rowOK fc43 6 36 fc43_rows fc43_g6
  | 7, _ => orth_of_rowOK fc43 7 36 fc43_rows fc43_g7
  | 8, _ => orth_of_rowOK fc43 8 36 fc43_rows fc43_g8
  | 9, _ => orth_of_rowOK fc43 9 36 fc43_rows fc43_g9
  | 10, _ => orth_of_rowOK fc43 10 36 fc43_rows fc43_g10
  | 11, _ => orth_of_rowOK fc43 11 36 fc43_rows fc43_g11
  | 12, _ => orth_of_rowOK fc43 12 36 fc43_rows fc43_g12
  | 13, _ => orth_of_rowOK fc43 13 36 fc43_rows fc43_g13
  | 14, _ => orth_of_rowOK fc43 14 36 fc43_rows fc43_g14
  | 15, _ => orth_of_rowOK fc43 15 36 fc43_rows fc43_g15
  | 16, _ => orth_of_rowOK fc43 16 36 fc43_rows fc43_g16
  | 17, _ => orth_of_rowOK fc43 17 36 fc43_rows fc43_g17
  | 18, _ => orth_of_rowOK fc43 18 36 fc43_rows fc43_g18
  | 19, _ => orth_of_rowOK fc43 19 36 fc43_rows fc43_g19
  | 20, _ => orth_of_rowOK fc43 20 36 fc43_rows fc43_g20
  | 21, _ => orth_of_rowOK fc43 21 36 fc43_rows fc43_g21
  | 22, _ => orth_of_rowOK fc43 22 36 fc43_rows fc43_g22
  | 23, _ => orth_of_rowOK fc43 23 36 fc43_rows fc43_g23
  | 24, _ => orth_of_rowOK fc43 24 36 fc43_rows fc43_g24
  | 25, _ => orth_of_rowOK fc43 25 36 fc43_rows fc43_g25
  | 26, _ => orth_of_rowOK fc43 26 36 fc43_rows fc43_g26
  | 27, _ => orth_of_rowOK fc43 27 36 fc43_rows fc43_g27
  | 28, _ => orth_of_rowOK fc43 28 36 fc43_rows fc43_g28
  | 29, _ => orth_of_rowOK fc43 29 36 fc43_rows fc43_g29
  | 30, _ => orth_of_rowOK fc43 30 36 fc43_rows fc43_g30
  | 31, _ => orth_of_rowOK fc43 31 36 fc43_rows fc43_g31
  | 32, _ => orth_of_rowOK fc43 32 36 fc43_rows fc43_g32
  | 33, _ => orth_of_rowOK fc43 33 36 fc43_rows fc43_g33
  | 34, _ => orth_of_rowOK fc43 34 36 fc43_rows fc43_g34
  | 35, _ => orth_of_rowOK fc43 35 36 fc43_rows fc43_g35
  | i + 36, h => absurd h (by omega)
theorem olh_43_36 : IsOLH 43 36 fc43 := ⟨fc43_len, fc43_rows, fc43_cols, fc43_orth⟩

end OLH
