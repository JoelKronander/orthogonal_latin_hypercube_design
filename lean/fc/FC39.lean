import FC39_p0
import FC39_p1
import FC39_p2
import FC39_p3

/-! The 39-run design with 32 columns is an orthogonal Latin hypercube. -/

namespace OLH

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem fc39_cols : ∀ j, j < 32 → (col fc39 j).Perm (levels 39)
  | 0, _ => fc39_c0
  | 1, _ => fc39_c1
  | 2, _ => fc39_c2
  | 3, _ => fc39_c3
  | 4, _ => fc39_c4
  | 5, _ => fc39_c5
  | 6, _ => fc39_c6
  | 7, _ => fc39_c7
  | 8, _ => fc39_c8
  | 9, _ => fc39_c9
  | 10, _ => fc39_c10
  | 11, _ => fc39_c11
  | 12, _ => fc39_c12
  | 13, _ => fc39_c13
  | 14, _ => fc39_c14
  | 15, _ => fc39_c15
  | 16, _ => fc39_c16
  | 17, _ => fc39_c17
  | 18, _ => fc39_c18
  | 19, _ => fc39_c19
  | 20, _ => fc39_c20
  | 21, _ => fc39_c21
  | 22, _ => fc39_c22
  | 23, _ => fc39_c23
  | 24, _ => fc39_c24
  | 25, _ => fc39_c25
  | 26, _ => fc39_c26
  | 27, _ => fc39_c27
  | 28, _ => fc39_c28
  | 29, _ => fc39_c29
  | 30, _ => fc39_c30
  | 31, _ => fc39_c31
  | j + 32, h => absurd h (by omega)
theorem fc39_orth : ∀ i, i < 32 → ∀ j, j < 32 → i ≠ j → dot (col fc39 i) (col fc39 j) = 0
  | 0, _ => orth_of_rowOK fc39 0 32 fc39_rows fc39_g0
  | 1, _ => orth_of_rowOK fc39 1 32 fc39_rows fc39_g1
  | 2, _ => orth_of_rowOK fc39 2 32 fc39_rows fc39_g2
  | 3, _ => orth_of_rowOK fc39 3 32 fc39_rows fc39_g3
  | 4, _ => orth_of_rowOK fc39 4 32 fc39_rows fc39_g4
  | 5, _ => orth_of_rowOK fc39 5 32 fc39_rows fc39_g5
  | 6, _ => orth_of_rowOK fc39 6 32 fc39_rows fc39_g6
  | 7, _ => orth_of_rowOK fc39 7 32 fc39_rows fc39_g7
  | 8, _ => orth_of_rowOK fc39 8 32 fc39_rows fc39_g8
  | 9, _ => orth_of_rowOK fc39 9 32 fc39_rows fc39_g9
  | 10, _ => orth_of_rowOK fc39 10 32 fc39_rows fc39_g10
  | 11, _ => orth_of_rowOK fc39 11 32 fc39_rows fc39_g11
  | 12, _ => orth_of_rowOK fc39 12 32 fc39_rows fc39_g12
  | 13, _ => orth_of_rowOK fc39 13 32 fc39_rows fc39_g13
  | 14, _ => orth_of_rowOK fc39 14 32 fc39_rows fc39_g14
  | 15, _ => orth_of_rowOK fc39 15 32 fc39_rows fc39_g15
  | 16, _ => orth_of_rowOK fc39 16 32 fc39_rows fc39_g16
  | 17, _ => orth_of_rowOK fc39 17 32 fc39_rows fc39_g17
  | 18, _ => orth_of_rowOK fc39 18 32 fc39_rows fc39_g18
  | 19, _ => orth_of_rowOK fc39 19 32 fc39_rows fc39_g19
  | 20, _ => orth_of_rowOK fc39 20 32 fc39_rows fc39_g20
  | 21, _ => orth_of_rowOK fc39 21 32 fc39_rows fc39_g21
  | 22, _ => orth_of_rowOK fc39 22 32 fc39_rows fc39_g22
  | 23, _ => orth_of_rowOK fc39 23 32 fc39_rows fc39_g23
  | 24, _ => orth_of_rowOK fc39 24 32 fc39_rows fc39_g24
  | 25, _ => orth_of_rowOK fc39 25 32 fc39_rows fc39_g25
  | 26, _ => orth_of_rowOK fc39 26 32 fc39_rows fc39_g26
  | 27, _ => orth_of_rowOK fc39 27 32 fc39_rows fc39_g27
  | 28, _ => orth_of_rowOK fc39 28 32 fc39_rows fc39_g28
  | 29, _ => orth_of_rowOK fc39 29 32 fc39_rows fc39_g29
  | 30, _ => orth_of_rowOK fc39 30 32 fc39_rows fc39_g30
  | 31, _ => orth_of_rowOK fc39 31 32 fc39_rows fc39_g31
  | i + 32, h => absurd h (by omega)
theorem olh_39_32 : IsOLH 39 32 fc39 := ⟨fc39_len, fc39_rows, fc39_cols, fc39_orth⟩

end OLH
