import FC32_p0
import FC32_p1
import FC32_p2

/-! The 32-run design with 28 columns is an orthogonal Latin hypercube. -/

namespace OLH

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem fc32_cols : ∀ j, j < 28 → (col fc32 j).Perm (levels 32)
  | 0, _ => fc32_c0
  | 1, _ => fc32_c1
  | 2, _ => fc32_c2
  | 3, _ => fc32_c3
  | 4, _ => fc32_c4
  | 5, _ => fc32_c5
  | 6, _ => fc32_c6
  | 7, _ => fc32_c7
  | 8, _ => fc32_c8
  | 9, _ => fc32_c9
  | 10, _ => fc32_c10
  | 11, _ => fc32_c11
  | 12, _ => fc32_c12
  | 13, _ => fc32_c13
  | 14, _ => fc32_c14
  | 15, _ => fc32_c15
  | 16, _ => fc32_c16
  | 17, _ => fc32_c17
  | 18, _ => fc32_c18
  | 19, _ => fc32_c19
  | 20, _ => fc32_c20
  | 21, _ => fc32_c21
  | 22, _ => fc32_c22
  | 23, _ => fc32_c23
  | 24, _ => fc32_c24
  | 25, _ => fc32_c25
  | 26, _ => fc32_c26
  | 27, _ => fc32_c27
  | j + 28, h => absurd h (by omega)
theorem fc32_orth : ∀ i, i < 28 → ∀ j, j < 28 → i ≠ j → dot (col fc32 i) (col fc32 j) = 0
  | 0, _ => orth_of_rowOK fc32 0 28 fc32_rows fc32_g0
  | 1, _ => orth_of_rowOK fc32 1 28 fc32_rows fc32_g1
  | 2, _ => orth_of_rowOK fc32 2 28 fc32_rows fc32_g2
  | 3, _ => orth_of_rowOK fc32 3 28 fc32_rows fc32_g3
  | 4, _ => orth_of_rowOK fc32 4 28 fc32_rows fc32_g4
  | 5, _ => orth_of_rowOK fc32 5 28 fc32_rows fc32_g5
  | 6, _ => orth_of_rowOK fc32 6 28 fc32_rows fc32_g6
  | 7, _ => orth_of_rowOK fc32 7 28 fc32_rows fc32_g7
  | 8, _ => orth_of_rowOK fc32 8 28 fc32_rows fc32_g8
  | 9, _ => orth_of_rowOK fc32 9 28 fc32_rows fc32_g9
  | 10, _ => orth_of_rowOK fc32 10 28 fc32_rows fc32_g10
  | 11, _ => orth_of_rowOK fc32 11 28 fc32_rows fc32_g11
  | 12, _ => orth_of_rowOK fc32 12 28 fc32_rows fc32_g12
  | 13, _ => orth_of_rowOK fc32 13 28 fc32_rows fc32_g13
  | 14, _ => orth_of_rowOK fc32 14 28 fc32_rows fc32_g14
  | 15, _ => orth_of_rowOK fc32 15 28 fc32_rows fc32_g15
  | 16, _ => orth_of_rowOK fc32 16 28 fc32_rows fc32_g16
  | 17, _ => orth_of_rowOK fc32 17 28 fc32_rows fc32_g17
  | 18, _ => orth_of_rowOK fc32 18 28 fc32_rows fc32_g18
  | 19, _ => orth_of_rowOK fc32 19 28 fc32_rows fc32_g19
  | 20, _ => orth_of_rowOK fc32 20 28 fc32_rows fc32_g20
  | 21, _ => orth_of_rowOK fc32 21 28 fc32_rows fc32_g21
  | 22, _ => orth_of_rowOK fc32 22 28 fc32_rows fc32_g22
  | 23, _ => orth_of_rowOK fc32 23 28 fc32_rows fc32_g23
  | 24, _ => orth_of_rowOK fc32 24 28 fc32_rows fc32_g24
  | 25, _ => orth_of_rowOK fc32 25 28 fc32_rows fc32_g25
  | 26, _ => orth_of_rowOK fc32 26 28 fc32_rows fc32_g26
  | 27, _ => orth_of_rowOK fc32 27 28 fc32_rows fc32_g27
  | i + 28, h => absurd h (by omega)
theorem olh_32_28 : IsOLH 32 28 fc32 := ⟨fc32_len, fc32_rows, fc32_cols, fc32_orth⟩

end OLH
