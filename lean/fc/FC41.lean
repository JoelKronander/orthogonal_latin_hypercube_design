import FC41_p0
import FC41_p1
import FC41_p2
import FC41_p3

/-! The 41-run design with 36 columns is an orthogonal Latin hypercube. -/

namespace OLH

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem fc41_cols : ∀ j, j < 36 → (col fc41 j).Perm (levels 41)
  | 0, _ => fc41_c0
  | 1, _ => fc41_c1
  | 2, _ => fc41_c2
  | 3, _ => fc41_c3
  | 4, _ => fc41_c4
  | 5, _ => fc41_c5
  | 6, _ => fc41_c6
  | 7, _ => fc41_c7
  | 8, _ => fc41_c8
  | 9, _ => fc41_c9
  | 10, _ => fc41_c10
  | 11, _ => fc41_c11
  | 12, _ => fc41_c12
  | 13, _ => fc41_c13
  | 14, _ => fc41_c14
  | 15, _ => fc41_c15
  | 16, _ => fc41_c16
  | 17, _ => fc41_c17
  | 18, _ => fc41_c18
  | 19, _ => fc41_c19
  | 20, _ => fc41_c20
  | 21, _ => fc41_c21
  | 22, _ => fc41_c22
  | 23, _ => fc41_c23
  | 24, _ => fc41_c24
  | 25, _ => fc41_c25
  | 26, _ => fc41_c26
  | 27, _ => fc41_c27
  | 28, _ => fc41_c28
  | 29, _ => fc41_c29
  | 30, _ => fc41_c30
  | 31, _ => fc41_c31
  | 32, _ => fc41_c32
  | 33, _ => fc41_c33
  | 34, _ => fc41_c34
  | 35, _ => fc41_c35
  | j + 36, h => absurd h (by omega)
theorem fc41_orth : ∀ i, i < 36 → ∀ j, j < 36 → i ≠ j → dot (col fc41 i) (col fc41 j) = 0
  | 0, _ => orth_of_rowOK fc41 0 36 fc41_rows fc41_g0
  | 1, _ => orth_of_rowOK fc41 1 36 fc41_rows fc41_g1
  | 2, _ => orth_of_rowOK fc41 2 36 fc41_rows fc41_g2
  | 3, _ => orth_of_rowOK fc41 3 36 fc41_rows fc41_g3
  | 4, _ => orth_of_rowOK fc41 4 36 fc41_rows fc41_g4
  | 5, _ => orth_of_rowOK fc41 5 36 fc41_rows fc41_g5
  | 6, _ => orth_of_rowOK fc41 6 36 fc41_rows fc41_g6
  | 7, _ => orth_of_rowOK fc41 7 36 fc41_rows fc41_g7
  | 8, _ => orth_of_rowOK fc41 8 36 fc41_rows fc41_g8
  | 9, _ => orth_of_rowOK fc41 9 36 fc41_rows fc41_g9
  | 10, _ => orth_of_rowOK fc41 10 36 fc41_rows fc41_g10
  | 11, _ => orth_of_rowOK fc41 11 36 fc41_rows fc41_g11
  | 12, _ => orth_of_rowOK fc41 12 36 fc41_rows fc41_g12
  | 13, _ => orth_of_rowOK fc41 13 36 fc41_rows fc41_g13
  | 14, _ => orth_of_rowOK fc41 14 36 fc41_rows fc41_g14
  | 15, _ => orth_of_rowOK fc41 15 36 fc41_rows fc41_g15
  | 16, _ => orth_of_rowOK fc41 16 36 fc41_rows fc41_g16
  | 17, _ => orth_of_rowOK fc41 17 36 fc41_rows fc41_g17
  | 18, _ => orth_of_rowOK fc41 18 36 fc41_rows fc41_g18
  | 19, _ => orth_of_rowOK fc41 19 36 fc41_rows fc41_g19
  | 20, _ => orth_of_rowOK fc41 20 36 fc41_rows fc41_g20
  | 21, _ => orth_of_rowOK fc41 21 36 fc41_rows fc41_g21
  | 22, _ => orth_of_rowOK fc41 22 36 fc41_rows fc41_g22
  | 23, _ => orth_of_rowOK fc41 23 36 fc41_rows fc41_g23
  | 24, _ => orth_of_rowOK fc41 24 36 fc41_rows fc41_g24
  | 25, _ => orth_of_rowOK fc41 25 36 fc41_rows fc41_g25
  | 26, _ => orth_of_rowOK fc41 26 36 fc41_rows fc41_g26
  | 27, _ => orth_of_rowOK fc41 27 36 fc41_rows fc41_g27
  | 28, _ => orth_of_rowOK fc41 28 36 fc41_rows fc41_g28
  | 29, _ => orth_of_rowOK fc41 29 36 fc41_rows fc41_g29
  | 30, _ => orth_of_rowOK fc41 30 36 fc41_rows fc41_g30
  | 31, _ => orth_of_rowOK fc41 31 36 fc41_rows fc41_g31
  | 32, _ => orth_of_rowOK fc41 32 36 fc41_rows fc41_g32
  | 33, _ => orth_of_rowOK fc41 33 36 fc41_rows fc41_g33
  | 34, _ => orth_of_rowOK fc41 34 36 fc41_rows fc41_g34
  | 35, _ => orth_of_rowOK fc41 35 36 fc41_rows fc41_g35
  | i + 36, h => absurd h (by omega)
theorem olh_41_36 : IsOLH 41 36 fc41 := ⟨fc41_len, fc41_rows, fc41_cols, fc41_orth⟩

end OLH
