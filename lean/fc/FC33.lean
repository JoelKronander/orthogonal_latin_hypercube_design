import FC33_p0
import FC33_p1
import FC33_p2

/-! The 33-run design with 28 columns is an orthogonal Latin hypercube. -/

namespace OLH

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem fc33_cols : ∀ j, j < 28 → (col fc33 j).Perm (levels 33)
  | 0, _ => fc33_c0
  | 1, _ => fc33_c1
  | 2, _ => fc33_c2
  | 3, _ => fc33_c3
  | 4, _ => fc33_c4
  | 5, _ => fc33_c5
  | 6, _ => fc33_c6
  | 7, _ => fc33_c7
  | 8, _ => fc33_c8
  | 9, _ => fc33_c9
  | 10, _ => fc33_c10
  | 11, _ => fc33_c11
  | 12, _ => fc33_c12
  | 13, _ => fc33_c13
  | 14, _ => fc33_c14
  | 15, _ => fc33_c15
  | 16, _ => fc33_c16
  | 17, _ => fc33_c17
  | 18, _ => fc33_c18
  | 19, _ => fc33_c19
  | 20, _ => fc33_c20
  | 21, _ => fc33_c21
  | 22, _ => fc33_c22
  | 23, _ => fc33_c23
  | 24, _ => fc33_c24
  | 25, _ => fc33_c25
  | 26, _ => fc33_c26
  | 27, _ => fc33_c27
  | j + 28, h => absurd h (by omega)
theorem fc33_orth : ∀ i, i < 28 → ∀ j, j < 28 → i ≠ j → dot (col fc33 i) (col fc33 j) = 0
  | 0, _ => orth_of_rowOK fc33 0 28 fc33_rows fc33_g0
  | 1, _ => orth_of_rowOK fc33 1 28 fc33_rows fc33_g1
  | 2, _ => orth_of_rowOK fc33 2 28 fc33_rows fc33_g2
  | 3, _ => orth_of_rowOK fc33 3 28 fc33_rows fc33_g3
  | 4, _ => orth_of_rowOK fc33 4 28 fc33_rows fc33_g4
  | 5, _ => orth_of_rowOK fc33 5 28 fc33_rows fc33_g5
  | 6, _ => orth_of_rowOK fc33 6 28 fc33_rows fc33_g6
  | 7, _ => orth_of_rowOK fc33 7 28 fc33_rows fc33_g7
  | 8, _ => orth_of_rowOK fc33 8 28 fc33_rows fc33_g8
  | 9, _ => orth_of_rowOK fc33 9 28 fc33_rows fc33_g9
  | 10, _ => orth_of_rowOK fc33 10 28 fc33_rows fc33_g10
  | 11, _ => orth_of_rowOK fc33 11 28 fc33_rows fc33_g11
  | 12, _ => orth_of_rowOK fc33 12 28 fc33_rows fc33_g12
  | 13, _ => orth_of_rowOK fc33 13 28 fc33_rows fc33_g13
  | 14, _ => orth_of_rowOK fc33 14 28 fc33_rows fc33_g14
  | 15, _ => orth_of_rowOK fc33 15 28 fc33_rows fc33_g15
  | 16, _ => orth_of_rowOK fc33 16 28 fc33_rows fc33_g16
  | 17, _ => orth_of_rowOK fc33 17 28 fc33_rows fc33_g17
  | 18, _ => orth_of_rowOK fc33 18 28 fc33_rows fc33_g18
  | 19, _ => orth_of_rowOK fc33 19 28 fc33_rows fc33_g19
  | 20, _ => orth_of_rowOK fc33 20 28 fc33_rows fc33_g20
  | 21, _ => orth_of_rowOK fc33 21 28 fc33_rows fc33_g21
  | 22, _ => orth_of_rowOK fc33 22 28 fc33_rows fc33_g22
  | 23, _ => orth_of_rowOK fc33 23 28 fc33_rows fc33_g23
  | 24, _ => orth_of_rowOK fc33 24 28 fc33_rows fc33_g24
  | 25, _ => orth_of_rowOK fc33 25 28 fc33_rows fc33_g25
  | 26, _ => orth_of_rowOK fc33 26 28 fc33_rows fc33_g26
  | 27, _ => orth_of_rowOK fc33 27 28 fc33_rows fc33_g27
  | i + 28, h => absurd h (by omega)
theorem olh_33_28 : IsOLH 33 28 fc33 := ⟨fc33_len, fc33_rows, fc33_cols, fc33_orth⟩

end OLH
