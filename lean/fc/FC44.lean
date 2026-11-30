import FC44_p0
import FC44_p1
import FC44_p2
import FC44_p3

/-! The 44-run design with 36 columns is an orthogonal Latin hypercube. -/

namespace OLH

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem fc44_cols : ∀ j, j < 36 → (col fc44 j).Perm (levels 44)
  | 0, _ => fc44_c0
  | 1, _ => fc44_c1
  | 2, _ => fc44_c2
  | 3, _ => fc44_c3
  | 4, _ => fc44_c4
  | 5, _ => fc44_c5
  | 6, _ => fc44_c6
  | 7, _ => fc44_c7
  | 8, _ => fc44_c8
  | 9, _ => fc44_c9
  | 10, _ => fc44_c10
  | 11, _ => fc44_c11
  | 12, _ => fc44_c12
  | 13, _ => fc44_c13
  | 14, _ => fc44_c14
  | 15, _ => fc44_c15
  | 16, _ => fc44_c16
  | 17, _ => fc44_c17
  | 18, _ => fc44_c18
  | 19, _ => fc44_c19
  | 20, _ => fc44_c20
  | 21, _ => fc44_c21
  | 22, _ => fc44_c22
  | 23, _ => fc44_c23
  | 24, _ => fc44_c24
  | 25, _ => fc44_c25
  | 26, _ => fc44_c26
  | 27, _ => fc44_c27
  | 28, _ => fc44_c28
  | 29, _ => fc44_c29
  | 30, _ => fc44_c30
  | 31, _ => fc44_c31
  | 32, _ => fc44_c32
  | 33, _ => fc44_c33
  | 34, _ => fc44_c34
  | 35, _ => fc44_c35
  | j + 36, h => absurd h (by omega)
theorem fc44_orth : ∀ i, i < 36 → ∀ j, j < 36 → i ≠ j → dot (col fc44 i) (col fc44 j) = 0
  | 0, _ => orth_of_rowOK fc44 0 36 fc44_rows fc44_g0
  | 1, _ => orth_of_rowOK fc44 1 36 fc44_rows fc44_g1
  | 2, _ => orth_of_rowOK fc44 2 36 fc44_rows fc44_g2
  | 3, _ => orth_of_rowOK fc44 3 36 fc44_rows fc44_g3
  | 4, _ => orth_of_rowOK fc44 4 36 fc44_rows fc44_g4
  | 5, _ => orth_of_rowOK fc44 5 36 fc44_rows fc44_g5
  | 6, _ => orth_of_rowOK fc44 6 36 fc44_rows fc44_g6
  | 7, _ => orth_of_rowOK fc44 7 36 fc44_rows fc44_g7
  | 8, _ => orth_of_rowOK fc44 8 36 fc44_rows fc44_g8
  | 9, _ => orth_of_rowOK fc44 9 36 fc44_rows fc44_g9
  | 10, _ => orth_of_rowOK fc44 10 36 fc44_rows fc44_g10
  | 11, _ => orth_of_rowOK fc44 11 36 fc44_rows fc44_g11
  | 12, _ => orth_of_rowOK fc44 12 36 fc44_rows fc44_g12
  | 13, _ => orth_of_rowOK fc44 13 36 fc44_rows fc44_g13
  | 14, _ => orth_of_rowOK fc44 14 36 fc44_rows fc44_g14
  | 15, _ => orth_of_rowOK fc44 15 36 fc44_rows fc44_g15
  | 16, _ => orth_of_rowOK fc44 16 36 fc44_rows fc44_g16
  | 17, _ => orth_of_rowOK fc44 17 36 fc44_rows fc44_g17
  | 18, _ => orth_of_rowOK fc44 18 36 fc44_rows fc44_g18
  | 19, _ => orth_of_rowOK fc44 19 36 fc44_rows fc44_g19
  | 20, _ => orth_of_rowOK fc44 20 36 fc44_rows fc44_g20
  | 21, _ => orth_of_rowOK fc44 21 36 fc44_rows fc44_g21
  | 22, _ => orth_of_rowOK fc44 22 36 fc44_rows fc44_g22
  | 23, _ => orth_of_rowOK fc44 23 36 fc44_rows fc44_g23
  | 24, _ => orth_of_rowOK fc44 24 36 fc44_rows fc44_g24
  | 25, _ => orth_of_rowOK fc44 25 36 fc44_rows fc44_g25
  | 26, _ => orth_of_rowOK fc44 26 36 fc44_rows fc44_g26
  | 27, _ => orth_of_rowOK fc44 27 36 fc44_rows fc44_g27
  | 28, _ => orth_of_rowOK fc44 28 36 fc44_rows fc44_g28
  | 29, _ => orth_of_rowOK fc44 29 36 fc44_rows fc44_g29
  | 30, _ => orth_of_rowOK fc44 30 36 fc44_rows fc44_g30
  | 31, _ => orth_of_rowOK fc44 31 36 fc44_rows fc44_g31
  | 32, _ => orth_of_rowOK fc44 32 36 fc44_rows fc44_g32
  | 33, _ => orth_of_rowOK fc44 33 36 fc44_rows fc44_g33
  | 34, _ => orth_of_rowOK fc44 34 36 fc44_rows fc44_g34
  | 35, _ => orth_of_rowOK fc44 35 36 fc44_rows fc44_g35
  | i + 36, h => absurd h (by omega)
theorem olh_44_36 : IsOLH 44 36 fc44 := ⟨fc44_len, fc44_rows, fc44_cols, fc44_orth⟩

end OLH
