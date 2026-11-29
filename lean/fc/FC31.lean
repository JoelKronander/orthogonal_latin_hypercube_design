import FC31_p0
import FC31_p1
import FC31_p2

/-! The 31-run design with 24 columns is an orthogonal Latin hypercube. -/

namespace OLH

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem fc31_cols : ∀ j, j < 24 → (col fc31 j).Perm (levels 31)
  | 0, _ => fc31_c0
  | 1, _ => fc31_c1
  | 2, _ => fc31_c2
  | 3, _ => fc31_c3
  | 4, _ => fc31_c4
  | 5, _ => fc31_c5
  | 6, _ => fc31_c6
  | 7, _ => fc31_c7
  | 8, _ => fc31_c8
  | 9, _ => fc31_c9
  | 10, _ => fc31_c10
  | 11, _ => fc31_c11
  | 12, _ => fc31_c12
  | 13, _ => fc31_c13
  | 14, _ => fc31_c14
  | 15, _ => fc31_c15
  | 16, _ => fc31_c16
  | 17, _ => fc31_c17
  | 18, _ => fc31_c18
  | 19, _ => fc31_c19
  | 20, _ => fc31_c20
  | 21, _ => fc31_c21
  | 22, _ => fc31_c22
  | 23, _ => fc31_c23
  | j + 24, h => absurd h (by omega)
theorem fc31_orth : ∀ i, i < 24 → ∀ j, j < 24 → i ≠ j → dot (col fc31 i) (col fc31 j) = 0
  | 0, _ => orth_of_rowOK fc31 0 24 fc31_rows fc31_g0
  | 1, _ => orth_of_rowOK fc31 1 24 fc31_rows fc31_g1
  | 2, _ => orth_of_rowOK fc31 2 24 fc31_rows fc31_g2
  | 3, _ => orth_of_rowOK fc31 3 24 fc31_rows fc31_g3
  | 4, _ => orth_of_rowOK fc31 4 24 fc31_rows fc31_g4
  | 5, _ => orth_of_rowOK fc31 5 24 fc31_rows fc31_g5
  | 6, _ => orth_of_rowOK fc31 6 24 fc31_rows fc31_g6
  | 7, _ => orth_of_rowOK fc31 7 24 fc31_rows fc31_g7
  | 8, _ => orth_of_rowOK fc31 8 24 fc31_rows fc31_g8
  | 9, _ => orth_of_rowOK fc31 9 24 fc31_rows fc31_g9
  | 10, _ => orth_of_rowOK fc31 10 24 fc31_rows fc31_g10
  | 11, _ => orth_of_rowOK fc31 11 24 fc31_rows fc31_g11
  | 12, _ => orth_of_rowOK fc31 12 24 fc31_rows fc31_g12
  | 13, _ => orth_of_rowOK fc31 13 24 fc31_rows fc31_g13
  | 14, _ => orth_of_rowOK fc31 14 24 fc31_rows fc31_g14
  | 15, _ => orth_of_rowOK fc31 15 24 fc31_rows fc31_g15
  | 16, _ => orth_of_rowOK fc31 16 24 fc31_rows fc31_g16
  | 17, _ => orth_of_rowOK fc31 17 24 fc31_rows fc31_g17
  | 18, _ => orth_of_rowOK fc31 18 24 fc31_rows fc31_g18
  | 19, _ => orth_of_rowOK fc31 19 24 fc31_rows fc31_g19
  | 20, _ => orth_of_rowOK fc31 20 24 fc31_rows fc31_g20
  | 21, _ => orth_of_rowOK fc31 21 24 fc31_rows fc31_g21
  | 22, _ => orth_of_rowOK fc31 22 24 fc31_rows fc31_g22
  | 23, _ => orth_of_rowOK fc31 23 24 fc31_rows fc31_g23
  | i + 24, h => absurd h (by omega)
theorem olh_31_24 : IsOLH 31 24 fc31 := ⟨fc31_len, fc31_rows, fc31_cols, fc31_orth⟩

end OLH
