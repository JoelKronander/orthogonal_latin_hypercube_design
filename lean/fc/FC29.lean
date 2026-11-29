import FC29_p0
import FC29_p1
import FC29_p2

/-! The 29-run design with 24 columns is an orthogonal Latin hypercube. -/

namespace OLH

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem fc29_cols : ∀ j, j < 24 → (col fc29 j).Perm (levels 29)
  | 0, _ => fc29_c0
  | 1, _ => fc29_c1
  | 2, _ => fc29_c2
  | 3, _ => fc29_c3
  | 4, _ => fc29_c4
  | 5, _ => fc29_c5
  | 6, _ => fc29_c6
  | 7, _ => fc29_c7
  | 8, _ => fc29_c8
  | 9, _ => fc29_c9
  | 10, _ => fc29_c10
  | 11, _ => fc29_c11
  | 12, _ => fc29_c12
  | 13, _ => fc29_c13
  | 14, _ => fc29_c14
  | 15, _ => fc29_c15
  | 16, _ => fc29_c16
  | 17, _ => fc29_c17
  | 18, _ => fc29_c18
  | 19, _ => fc29_c19
  | 20, _ => fc29_c20
  | 21, _ => fc29_c21
  | 22, _ => fc29_c22
  | 23, _ => fc29_c23
  | j + 24, h => absurd h (by omega)
theorem fc29_orth : ∀ i, i < 24 → ∀ j, j < 24 → i ≠ j → dot (col fc29 i) (col fc29 j) = 0
  | 0, _ => orth_of_rowOK fc29 0 24 fc29_rows fc29_g0
  | 1, _ => orth_of_rowOK fc29 1 24 fc29_rows fc29_g1
  | 2, _ => orth_of_rowOK fc29 2 24 fc29_rows fc29_g2
  | 3, _ => orth_of_rowOK fc29 3 24 fc29_rows fc29_g3
  | 4, _ => orth_of_rowOK fc29 4 24 fc29_rows fc29_g4
  | 5, _ => orth_of_rowOK fc29 5 24 fc29_rows fc29_g5
  | 6, _ => orth_of_rowOK fc29 6 24 fc29_rows fc29_g6
  | 7, _ => orth_of_rowOK fc29 7 24 fc29_rows fc29_g7
  | 8, _ => orth_of_rowOK fc29 8 24 fc29_rows fc29_g8
  | 9, _ => orth_of_rowOK fc29 9 24 fc29_rows fc29_g9
  | 10, _ => orth_of_rowOK fc29 10 24 fc29_rows fc29_g10
  | 11, _ => orth_of_rowOK fc29 11 24 fc29_rows fc29_g11
  | 12, _ => orth_of_rowOK fc29 12 24 fc29_rows fc29_g12
  | 13, _ => orth_of_rowOK fc29 13 24 fc29_rows fc29_g13
  | 14, _ => orth_of_rowOK fc29 14 24 fc29_rows fc29_g14
  | 15, _ => orth_of_rowOK fc29 15 24 fc29_rows fc29_g15
  | 16, _ => orth_of_rowOK fc29 16 24 fc29_rows fc29_g16
  | 17, _ => orth_of_rowOK fc29 17 24 fc29_rows fc29_g17
  | 18, _ => orth_of_rowOK fc29 18 24 fc29_rows fc29_g18
  | 19, _ => orth_of_rowOK fc29 19 24 fc29_rows fc29_g19
  | 20, _ => orth_of_rowOK fc29 20 24 fc29_rows fc29_g20
  | 21, _ => orth_of_rowOK fc29 21 24 fc29_rows fc29_g21
  | 22, _ => orth_of_rowOK fc29 22 24 fc29_rows fc29_g22
  | 23, _ => orth_of_rowOK fc29 23 24 fc29_rows fc29_g23
  | i + 24, h => absurd h (by omega)
theorem olh_29_24 : IsOLH 29 24 fc29 := ⟨fc29_len, fc29_rows, fc29_cols, fc29_orth⟩

end OLH
