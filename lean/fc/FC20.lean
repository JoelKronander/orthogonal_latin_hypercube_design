import FC20_p0
import FC20_p1

/-! The 20-run design with 12 columns is an orthogonal Latin hypercube. -/

namespace OLH

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem fc20_cols : ∀ j, j < 12 → (col fc20 j).Perm (levels 20)
  | 0, _ => fc20_c0
  | 1, _ => fc20_c1
  | 2, _ => fc20_c2
  | 3, _ => fc20_c3
  | 4, _ => fc20_c4
  | 5, _ => fc20_c5
  | 6, _ => fc20_c6
  | 7, _ => fc20_c7
  | 8, _ => fc20_c8
  | 9, _ => fc20_c9
  | 10, _ => fc20_c10
  | 11, _ => fc20_c11
  | j + 12, h => absurd h (by omega)
theorem fc20_orth : ∀ i, i < 12 → ∀ j, j < 12 → i ≠ j → dot (col fc20 i) (col fc20 j) = 0
  | 0, _ => orth_of_rowOK fc20 0 12 fc20_rows fc20_g0
  | 1, _ => orth_of_rowOK fc20 1 12 fc20_rows fc20_g1
  | 2, _ => orth_of_rowOK fc20 2 12 fc20_rows fc20_g2
  | 3, _ => orth_of_rowOK fc20 3 12 fc20_rows fc20_g3
  | 4, _ => orth_of_rowOK fc20 4 12 fc20_rows fc20_g4
  | 5, _ => orth_of_rowOK fc20 5 12 fc20_rows fc20_g5
  | 6, _ => orth_of_rowOK fc20 6 12 fc20_rows fc20_g6
  | 7, _ => orth_of_rowOK fc20 7 12 fc20_rows fc20_g7
  | 8, _ => orth_of_rowOK fc20 8 12 fc20_rows fc20_g8
  | 9, _ => orth_of_rowOK fc20 9 12 fc20_rows fc20_g9
  | 10, _ => orth_of_rowOK fc20 10 12 fc20_rows fc20_g10
  | 11, _ => orth_of_rowOK fc20 11 12 fc20_rows fc20_g11
  | i + 12, h => absurd h (by omega)
theorem olh_20_12 : IsOLH 20 12 fc20 := ⟨fc20_len, fc20_rows, fc20_cols, fc20_orth⟩

end OLH
