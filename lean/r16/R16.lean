import R16_p0
import R16_p1

/-! The 16-run design with 14 columns is an orthogonal Latin hypercube. -/

namespace OLH

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem rule16_cols : ∀ j, j < 14 → (col rule16 j).Perm (levels 16)
  | 0, _ => rule16_c0
  | 1, _ => rule16_c1
  | 2, _ => rule16_c2
  | 3, _ => rule16_c3
  | 4, _ => rule16_c4
  | 5, _ => rule16_c5
  | 6, _ => rule16_c6
  | 7, _ => rule16_c7
  | 8, _ => rule16_c8
  | 9, _ => rule16_c9
  | 10, _ => rule16_c10
  | 11, _ => rule16_c11
  | 12, _ => rule16_c12
  | 13, _ => rule16_c13
  | j + 14, h => absurd h (by omega)
theorem rule16_orth : ∀ i, i < 14 → ∀ j, j < 14 → i ≠ j → dot (col rule16 i) (col rule16 j) = 0
  | 0, _ => orth_of_rowOK rule16 0 14 rule16_rows rule16_g0
  | 1, _ => orth_of_rowOK rule16 1 14 rule16_rows rule16_g1
  | 2, _ => orth_of_rowOK rule16 2 14 rule16_rows rule16_g2
  | 3, _ => orth_of_rowOK rule16 3 14 rule16_rows rule16_g3
  | 4, _ => orth_of_rowOK rule16 4 14 rule16_rows rule16_g4
  | 5, _ => orth_of_rowOK rule16 5 14 rule16_rows rule16_g5
  | 6, _ => orth_of_rowOK rule16 6 14 rule16_rows rule16_g6
  | 7, _ => orth_of_rowOK rule16 7 14 rule16_rows rule16_g7
  | 8, _ => orth_of_rowOK rule16 8 14 rule16_rows rule16_g8
  | 9, _ => orth_of_rowOK rule16 9 14 rule16_rows rule16_g9
  | 10, _ => orth_of_rowOK rule16 10 14 rule16_rows rule16_g10
  | 11, _ => orth_of_rowOK rule16 11 14 rule16_rows rule16_g11
  | 12, _ => orth_of_rowOK rule16 12 14 rule16_rows rule16_g12
  | 13, _ => orth_of_rowOK rule16 13 14 rule16_rows rule16_g13
  | i + 14, h => absurd h (by omega)
theorem olh_16_14 : IsOLH 16 14 rule16 := ⟨rule16_len, rule16_rows, rule16_cols, rule16_orth⟩

end OLH
