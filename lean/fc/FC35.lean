import FC35_p0
import FC35_p1
import FC35_p2

/-! The 35-run design with 28 columns is an orthogonal Latin hypercube. -/

namespace OLH

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem fc35_cols : ∀ j, j < 28 → (col fc35 j).Perm (levels 35)
  | 0, _ => fc35_c0
  | 1, _ => fc35_c1
  | 2, _ => fc35_c2
  | 3, _ => fc35_c3
  | 4, _ => fc35_c4
  | 5, _ => fc35_c5
  | 6, _ => fc35_c6
  | 7, _ => fc35_c7
  | 8, _ => fc35_c8
  | 9, _ => fc35_c9
  | 10, _ => fc35_c10
  | 11, _ => fc35_c11
  | 12, _ => fc35_c12
  | 13, _ => fc35_c13
  | 14, _ => fc35_c14
  | 15, _ => fc35_c15
  | 16, _ => fc35_c16
  | 17, _ => fc35_c17
  | 18, _ => fc35_c18
  | 19, _ => fc35_c19
  | 20, _ => fc35_c20
  | 21, _ => fc35_c21
  | 22, _ => fc35_c22
  | 23, _ => fc35_c23
  | 24, _ => fc35_c24
  | 25, _ => fc35_c25
  | 26, _ => fc35_c26
  | 27, _ => fc35_c27
  | j + 28, h => absurd h (by omega)
theorem fc35_orth : ∀ i, i < 28 → ∀ j, j < 28 → i ≠ j → dot (col fc35 i) (col fc35 j) = 0
  | 0, _ => orth_of_rowOK fc35 0 28 fc35_rows fc35_g0
  | 1, _ => orth_of_rowOK fc35 1 28 fc35_rows fc35_g1
  | 2, _ => orth_of_rowOK fc35 2 28 fc35_rows fc35_g2
  | 3, _ => orth_of_rowOK fc35 3 28 fc35_rows fc35_g3
  | 4, _ => orth_of_rowOK fc35 4 28 fc35_rows fc35_g4
  | 5, _ => orth_of_rowOK fc35 5 28 fc35_rows fc35_g5
  | 6, _ => orth_of_rowOK fc35 6 28 fc35_rows fc35_g6
  | 7, _ => orth_of_rowOK fc35 7 28 fc35_rows fc35_g7
  | 8, _ => orth_of_rowOK fc35 8 28 fc35_rows fc35_g8
  | 9, _ => orth_of_rowOK fc35 9 28 fc35_rows fc35_g9
  | 10, _ => orth_of_rowOK fc35 10 28 fc35_rows fc35_g10
  | 11, _ => orth_of_rowOK fc35 11 28 fc35_rows fc35_g11
  | 12, _ => orth_of_rowOK fc35 12 28 fc35_rows fc35_g12
  | 13, _ => orth_of_rowOK fc35 13 28 fc35_rows fc35_g13
  | 14, _ => orth_of_rowOK fc35 14 28 fc35_rows fc35_g14
  | 15, _ => orth_of_rowOK fc35 15 28 fc35_rows fc35_g15
  | 16, _ => orth_of_rowOK fc35 16 28 fc35_rows fc35_g16
  | 17, _ => orth_of_rowOK fc35 17 28 fc35_rows fc35_g17
  | 18, _ => orth_of_rowOK fc35 18 28 fc35_rows fc35_g18
  | 19, _ => orth_of_rowOK fc35 19 28 fc35_rows fc35_g19
  | 20, _ => orth_of_rowOK fc35 20 28 fc35_rows fc35_g20
  | 21, _ => orth_of_rowOK fc35 21 28 fc35_rows fc35_g21
  | 22, _ => orth_of_rowOK fc35 22 28 fc35_rows fc35_g22
  | 23, _ => orth_of_rowOK fc35 23 28 fc35_rows fc35_g23
  | 24, _ => orth_of_rowOK fc35 24 28 fc35_rows fc35_g24
  | 25, _ => orth_of_rowOK fc35 25 28 fc35_rows fc35_g25
  | 26, _ => orth_of_rowOK fc35 26 28 fc35_rows fc35_g26
  | 27, _ => orth_of_rowOK fc35 27 28 fc35_rows fc35_g27
  | i + 28, h => absurd h (by omega)
theorem olh_35_28 : IsOLH 35 28 fc35 := ⟨fc35_len, fc35_rows, fc35_cols, fc35_orth⟩

end OLH
