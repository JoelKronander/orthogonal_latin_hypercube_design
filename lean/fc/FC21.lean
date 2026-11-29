import FC21_p0
import FC21_p1

/-! The 21-run design with 12 columns is an orthogonal Latin hypercube. -/

namespace OLH

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem fc21_cols : ∀ j, j < 12 → (col fc21 j).Perm (levels 21)
  | 0, _ => fc21_c0
  | 1, _ => fc21_c1
  | 2, _ => fc21_c2
  | 3, _ => fc21_c3
  | 4, _ => fc21_c4
  | 5, _ => fc21_c5
  | 6, _ => fc21_c6
  | 7, _ => fc21_c7
  | 8, _ => fc21_c8
  | 9, _ => fc21_c9
  | 10, _ => fc21_c10
  | 11, _ => fc21_c11
  | j + 12, h => absurd h (by omega)
theorem fc21_orth : ∀ i, i < 12 → ∀ j, j < 12 → i ≠ j → dot (col fc21 i) (col fc21 j) = 0
  | 0, _ => orth_of_rowOK fc21 0 12 fc21_rows fc21_g0
  | 1, _ => orth_of_rowOK fc21 1 12 fc21_rows fc21_g1
  | 2, _ => orth_of_rowOK fc21 2 12 fc21_rows fc21_g2
  | 3, _ => orth_of_rowOK fc21 3 12 fc21_rows fc21_g3
  | 4, _ => orth_of_rowOK fc21 4 12 fc21_rows fc21_g4
  | 5, _ => orth_of_rowOK fc21 5 12 fc21_rows fc21_g5
  | 6, _ => orth_of_rowOK fc21 6 12 fc21_rows fc21_g6
  | 7, _ => orth_of_rowOK fc21 7 12 fc21_rows fc21_g7
  | 8, _ => orth_of_rowOK fc21 8 12 fc21_rows fc21_g8
  | 9, _ => orth_of_rowOK fc21 9 12 fc21_rows fc21_g9
  | 10, _ => orth_of_rowOK fc21 10 12 fc21_rows fc21_g10
  | 11, _ => orth_of_rowOK fc21 11 12 fc21_rows fc21_g11
  | i + 12, h => absurd h (by omega)
theorem olh_21_12 : IsOLH 21 12 fc21 := ⟨fc21_len, fc21_rows, fc21_cols, fc21_orth⟩

end OLH
