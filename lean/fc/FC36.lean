import FC36_p0
import FC36_p1
import FC36_p2

/-! The 36-run design with 28 columns is an orthogonal Latin hypercube. -/

namespace OLH

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem fc36_cols : ∀ j, j < 28 → (col fc36 j).Perm (levels 36)
  | 0, _ => fc36_c0
  | 1, _ => fc36_c1
  | 2, _ => fc36_c2
  | 3, _ => fc36_c3
  | 4, _ => fc36_c4
  | 5, _ => fc36_c5
  | 6, _ => fc36_c6
  | 7, _ => fc36_c7
  | 8, _ => fc36_c8
  | 9, _ => fc36_c9
  | 10, _ => fc36_c10
  | 11, _ => fc36_c11
  | 12, _ => fc36_c12
  | 13, _ => fc36_c13
  | 14, _ => fc36_c14
  | 15, _ => fc36_c15
  | 16, _ => fc36_c16
  | 17, _ => fc36_c17
  | 18, _ => fc36_c18
  | 19, _ => fc36_c19
  | 20, _ => fc36_c20
  | 21, _ => fc36_c21
  | 22, _ => fc36_c22
  | 23, _ => fc36_c23
  | 24, _ => fc36_c24
  | 25, _ => fc36_c25
  | 26, _ => fc36_c26
  | 27, _ => fc36_c27
  | j + 28, h => absurd h (by omega)
theorem fc36_orth : ∀ i, i < 28 → ∀ j, j < 28 → i ≠ j → dot (col fc36 i) (col fc36 j) = 0
  | 0, _ => orth_of_rowOK fc36 0 28 fc36_rows fc36_g0
  | 1, _ => orth_of_rowOK fc36 1 28 fc36_rows fc36_g1
  | 2, _ => orth_of_rowOK fc36 2 28 fc36_rows fc36_g2
  | 3, _ => orth_of_rowOK fc36 3 28 fc36_rows fc36_g3
  | 4, _ => orth_of_rowOK fc36 4 28 fc36_rows fc36_g4
  | 5, _ => orth_of_rowOK fc36 5 28 fc36_rows fc36_g5
  | 6, _ => orth_of_rowOK fc36 6 28 fc36_rows fc36_g6
  | 7, _ => orth_of_rowOK fc36 7 28 fc36_rows fc36_g7
  | 8, _ => orth_of_rowOK fc36 8 28 fc36_rows fc36_g8
  | 9, _ => orth_of_rowOK fc36 9 28 fc36_rows fc36_g9
  | 10, _ => orth_of_rowOK fc36 10 28 fc36_rows fc36_g10
  | 11, _ => orth_of_rowOK fc36 11 28 fc36_rows fc36_g11
  | 12, _ => orth_of_rowOK fc36 12 28 fc36_rows fc36_g12
  | 13, _ => orth_of_rowOK fc36 13 28 fc36_rows fc36_g13
  | 14, _ => orth_of_rowOK fc36 14 28 fc36_rows fc36_g14
  | 15, _ => orth_of_rowOK fc36 15 28 fc36_rows fc36_g15
  | 16, _ => orth_of_rowOK fc36 16 28 fc36_rows fc36_g16
  | 17, _ => orth_of_rowOK fc36 17 28 fc36_rows fc36_g17
  | 18, _ => orth_of_rowOK fc36 18 28 fc36_rows fc36_g18
  | 19, _ => orth_of_rowOK fc36 19 28 fc36_rows fc36_g19
  | 20, _ => orth_of_rowOK fc36 20 28 fc36_rows fc36_g20
  | 21, _ => orth_of_rowOK fc36 21 28 fc36_rows fc36_g21
  | 22, _ => orth_of_rowOK fc36 22 28 fc36_rows fc36_g22
  | 23, _ => orth_of_rowOK fc36 23 28 fc36_rows fc36_g23
  | 24, _ => orth_of_rowOK fc36 24 28 fc36_rows fc36_g24
  | 25, _ => orth_of_rowOK fc36 25 28 fc36_rows fc36_g25
  | 26, _ => orth_of_rowOK fc36 26 28 fc36_rows fc36_g26
  | 27, _ => orth_of_rowOK fc36 27 28 fc36_rows fc36_g27
  | i + 28, h => absurd h (by omega)
theorem olh_36_28 : IsOLH 36 28 fc36 := ⟨fc36_len, fc36_rows, fc36_cols, fc36_orth⟩

end OLH
