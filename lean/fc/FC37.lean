import FC37_p0
import FC37_p1
import FC37_p2

/-! The 37-run design with 28 columns is an orthogonal Latin hypercube. -/

namespace OLH

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem fc37_cols : ∀ j, j < 28 → (col fc37 j).Perm (levels 37)
  | 0, _ => fc37_c0
  | 1, _ => fc37_c1
  | 2, _ => fc37_c2
  | 3, _ => fc37_c3
  | 4, _ => fc37_c4
  | 5, _ => fc37_c5
  | 6, _ => fc37_c6
  | 7, _ => fc37_c7
  | 8, _ => fc37_c8
  | 9, _ => fc37_c9
  | 10, _ => fc37_c10
  | 11, _ => fc37_c11
  | 12, _ => fc37_c12
  | 13, _ => fc37_c13
  | 14, _ => fc37_c14
  | 15, _ => fc37_c15
  | 16, _ => fc37_c16
  | 17, _ => fc37_c17
  | 18, _ => fc37_c18
  | 19, _ => fc37_c19
  | 20, _ => fc37_c20
  | 21, _ => fc37_c21
  | 22, _ => fc37_c22
  | 23, _ => fc37_c23
  | 24, _ => fc37_c24
  | 25, _ => fc37_c25
  | 26, _ => fc37_c26
  | 27, _ => fc37_c27
  | j + 28, h => absurd h (by omega)
theorem fc37_orth : ∀ i, i < 28 → ∀ j, j < 28 → i ≠ j → dot (col fc37 i) (col fc37 j) = 0
  | 0, _ => orth_of_rowOK fc37 0 28 fc37_rows fc37_g0
  | 1, _ => orth_of_rowOK fc37 1 28 fc37_rows fc37_g1
  | 2, _ => orth_of_rowOK fc37 2 28 fc37_rows fc37_g2
  | 3, _ => orth_of_rowOK fc37 3 28 fc37_rows fc37_g3
  | 4, _ => orth_of_rowOK fc37 4 28 fc37_rows fc37_g4
  | 5, _ => orth_of_rowOK fc37 5 28 fc37_rows fc37_g5
  | 6, _ => orth_of_rowOK fc37 6 28 fc37_rows fc37_g6
  | 7, _ => orth_of_rowOK fc37 7 28 fc37_rows fc37_g7
  | 8, _ => orth_of_rowOK fc37 8 28 fc37_rows fc37_g8
  | 9, _ => orth_of_rowOK fc37 9 28 fc37_rows fc37_g9
  | 10, _ => orth_of_rowOK fc37 10 28 fc37_rows fc37_g10
  | 11, _ => orth_of_rowOK fc37 11 28 fc37_rows fc37_g11
  | 12, _ => orth_of_rowOK fc37 12 28 fc37_rows fc37_g12
  | 13, _ => orth_of_rowOK fc37 13 28 fc37_rows fc37_g13
  | 14, _ => orth_of_rowOK fc37 14 28 fc37_rows fc37_g14
  | 15, _ => orth_of_rowOK fc37 15 28 fc37_rows fc37_g15
  | 16, _ => orth_of_rowOK fc37 16 28 fc37_rows fc37_g16
  | 17, _ => orth_of_rowOK fc37 17 28 fc37_rows fc37_g17
  | 18, _ => orth_of_rowOK fc37 18 28 fc37_rows fc37_g18
  | 19, _ => orth_of_rowOK fc37 19 28 fc37_rows fc37_g19
  | 20, _ => orth_of_rowOK fc37 20 28 fc37_rows fc37_g20
  | 21, _ => orth_of_rowOK fc37 21 28 fc37_rows fc37_g21
  | 22, _ => orth_of_rowOK fc37 22 28 fc37_rows fc37_g22
  | 23, _ => orth_of_rowOK fc37 23 28 fc37_rows fc37_g23
  | 24, _ => orth_of_rowOK fc37 24 28 fc37_rows fc37_g24
  | 25, _ => orth_of_rowOK fc37 25 28 fc37_rows fc37_g25
  | 26, _ => orth_of_rowOK fc37 26 28 fc37_rows fc37_g26
  | 27, _ => orth_of_rowOK fc37 27 28 fc37_rows fc37_g27
  | i + 28, h => absurd h (by omega)
theorem olh_37_28 : IsOLH 37 28 fc37 := ⟨fc37_len, fc37_rows, fc37_cols, fc37_orth⟩

end OLH
