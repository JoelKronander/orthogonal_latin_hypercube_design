import FC17_p0
import FC17_p1

/-! The 17-run design with 12 columns is an orthogonal Latin hypercube. -/

namespace OLH

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem fc17_cols : ∀ j, j < 12 → (col fc17 j).Perm (levels 17)
  | 0, _ => fc17_c0
  | 1, _ => fc17_c1
  | 2, _ => fc17_c2
  | 3, _ => fc17_c3
  | 4, _ => fc17_c4
  | 5, _ => fc17_c5
  | 6, _ => fc17_c6
  | 7, _ => fc17_c7
  | 8, _ => fc17_c8
  | 9, _ => fc17_c9
  | 10, _ => fc17_c10
  | 11, _ => fc17_c11
  | j + 12, h => absurd h (by omega)
theorem fc17_orth : ∀ i, i < 12 → ∀ j, j < 12 → i ≠ j → dot (col fc17 i) (col fc17 j) = 0
  | 0, _ => orth_of_rowOK fc17 0 12 fc17_rows fc17_g0
  | 1, _ => orth_of_rowOK fc17 1 12 fc17_rows fc17_g1
  | 2, _ => orth_of_rowOK fc17 2 12 fc17_rows fc17_g2
  | 3, _ => orth_of_rowOK fc17 3 12 fc17_rows fc17_g3
  | 4, _ => orth_of_rowOK fc17 4 12 fc17_rows fc17_g4
  | 5, _ => orth_of_rowOK fc17 5 12 fc17_rows fc17_g5
  | 6, _ => orth_of_rowOK fc17 6 12 fc17_rows fc17_g6
  | 7, _ => orth_of_rowOK fc17 7 12 fc17_rows fc17_g7
  | 8, _ => orth_of_rowOK fc17 8 12 fc17_rows fc17_g8
  | 9, _ => orth_of_rowOK fc17 9 12 fc17_rows fc17_g9
  | 10, _ => orth_of_rowOK fc17 10 12 fc17_rows fc17_g10
  | 11, _ => orth_of_rowOK fc17 11 12 fc17_rows fc17_g11
  | i + 12, h => absurd h (by omega)
theorem olh_17_12 : IsOLH 17 12 fc17 := ⟨fc17_len, fc17_rows, fc17_cols, fc17_orth⟩

end OLH
