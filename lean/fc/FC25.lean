import FC25_p0
import FC25_p1

/-! The 25-run design with 16 columns is an orthogonal Latin hypercube. -/

namespace OLH

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem fc25_cols : ∀ j, j < 16 → (col fc25 j).Perm (levels 25)
  | 0, _ => fc25_c0
  | 1, _ => fc25_c1
  | 2, _ => fc25_c2
  | 3, _ => fc25_c3
  | 4, _ => fc25_c4
  | 5, _ => fc25_c5
  | 6, _ => fc25_c6
  | 7, _ => fc25_c7
  | 8, _ => fc25_c8
  | 9, _ => fc25_c9
  | 10, _ => fc25_c10
  | 11, _ => fc25_c11
  | 12, _ => fc25_c12
  | 13, _ => fc25_c13
  | 14, _ => fc25_c14
  | 15, _ => fc25_c15
  | j + 16, h => absurd h (by omega)
theorem fc25_orth : ∀ i, i < 16 → ∀ j, j < 16 → i ≠ j → dot (col fc25 i) (col fc25 j) = 0
  | 0, _ => orth_of_rowOK fc25 0 16 fc25_rows fc25_g0
  | 1, _ => orth_of_rowOK fc25 1 16 fc25_rows fc25_g1
  | 2, _ => orth_of_rowOK fc25 2 16 fc25_rows fc25_g2
  | 3, _ => orth_of_rowOK fc25 3 16 fc25_rows fc25_g3
  | 4, _ => orth_of_rowOK fc25 4 16 fc25_rows fc25_g4
  | 5, _ => orth_of_rowOK fc25 5 16 fc25_rows fc25_g5
  | 6, _ => orth_of_rowOK fc25 6 16 fc25_rows fc25_g6
  | 7, _ => orth_of_rowOK fc25 7 16 fc25_rows fc25_g7
  | 8, _ => orth_of_rowOK fc25 8 16 fc25_rows fc25_g8
  | 9, _ => orth_of_rowOK fc25 9 16 fc25_rows fc25_g9
  | 10, _ => orth_of_rowOK fc25 10 16 fc25_rows fc25_g10
  | 11, _ => orth_of_rowOK fc25 11 16 fc25_rows fc25_g11
  | 12, _ => orth_of_rowOK fc25 12 16 fc25_rows fc25_g12
  | 13, _ => orth_of_rowOK fc25 13 16 fc25_rows fc25_g13
  | 14, _ => orth_of_rowOK fc25 14 16 fc25_rows fc25_g14
  | 15, _ => orth_of_rowOK fc25 15 16 fc25_rows fc25_g15
  | i + 16, h => absurd h (by omega)
theorem olh_25_16 : IsOLH 25 16 fc25 := ⟨fc25_len, fc25_rows, fc25_cols, fc25_orth⟩

end OLH
