import FC40_p0
import FC40_p1
import FC40_p2
import FC40_p3

/-! The 40-run design with 36 columns is an orthogonal Latin hypercube. -/

namespace OLH

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem fc40_cols : ∀ j, j < 36 → (col fc40 j).Perm (levels 40)
  | 0, _ => fc40_c0
  | 1, _ => fc40_c1
  | 2, _ => fc40_c2
  | 3, _ => fc40_c3
  | 4, _ => fc40_c4
  | 5, _ => fc40_c5
  | 6, _ => fc40_c6
  | 7, _ => fc40_c7
  | 8, _ => fc40_c8
  | 9, _ => fc40_c9
  | 10, _ => fc40_c10
  | 11, _ => fc40_c11
  | 12, _ => fc40_c12
  | 13, _ => fc40_c13
  | 14, _ => fc40_c14
  | 15, _ => fc40_c15
  | 16, _ => fc40_c16
  | 17, _ => fc40_c17
  | 18, _ => fc40_c18
  | 19, _ => fc40_c19
  | 20, _ => fc40_c20
  | 21, _ => fc40_c21
  | 22, _ => fc40_c22
  | 23, _ => fc40_c23
  | 24, _ => fc40_c24
  | 25, _ => fc40_c25
  | 26, _ => fc40_c26
  | 27, _ => fc40_c27
  | 28, _ => fc40_c28
  | 29, _ => fc40_c29
  | 30, _ => fc40_c30
  | 31, _ => fc40_c31
  | 32, _ => fc40_c32
  | 33, _ => fc40_c33
  | 34, _ => fc40_c34
  | 35, _ => fc40_c35
  | j + 36, h => absurd h (by omega)
theorem fc40_orth : ∀ i, i < 36 → ∀ j, j < 36 → i ≠ j → dot (col fc40 i) (col fc40 j) = 0
  | 0, _ => orth_of_rowOK fc40 0 36 fc40_rows fc40_g0
  | 1, _ => orth_of_rowOK fc40 1 36 fc40_rows fc40_g1
  | 2, _ => orth_of_rowOK fc40 2 36 fc40_rows fc40_g2
  | 3, _ => orth_of_rowOK fc40 3 36 fc40_rows fc40_g3
  | 4, _ => orth_of_rowOK fc40 4 36 fc40_rows fc40_g4
  | 5, _ => orth_of_rowOK fc40 5 36 fc40_rows fc40_g5
  | 6, _ => orth_of_rowOK fc40 6 36 fc40_rows fc40_g6
  | 7, _ => orth_of_rowOK fc40 7 36 fc40_rows fc40_g7
  | 8, _ => orth_of_rowOK fc40 8 36 fc40_rows fc40_g8
  | 9, _ => orth_of_rowOK fc40 9 36 fc40_rows fc40_g9
  | 10, _ => orth_of_rowOK fc40 10 36 fc40_rows fc40_g10
  | 11, _ => orth_of_rowOK fc40 11 36 fc40_rows fc40_g11
  | 12, _ => orth_of_rowOK fc40 12 36 fc40_rows fc40_g12
  | 13, _ => orth_of_rowOK fc40 13 36 fc40_rows fc40_g13
  | 14, _ => orth_of_rowOK fc40 14 36 fc40_rows fc40_g14
  | 15, _ => orth_of_rowOK fc40 15 36 fc40_rows fc40_g15
  | 16, _ => orth_of_rowOK fc40 16 36 fc40_rows fc40_g16
  | 17, _ => orth_of_rowOK fc40 17 36 fc40_rows fc40_g17
  | 18, _ => orth_of_rowOK fc40 18 36 fc40_rows fc40_g18
  | 19, _ => orth_of_rowOK fc40 19 36 fc40_rows fc40_g19
  | 20, _ => orth_of_rowOK fc40 20 36 fc40_rows fc40_g20
  | 21, _ => orth_of_rowOK fc40 21 36 fc40_rows fc40_g21
  | 22, _ => orth_of_rowOK fc40 22 36 fc40_rows fc40_g22
  | 23, _ => orth_of_rowOK fc40 23 36 fc40_rows fc40_g23
  | 24, _ => orth_of_rowOK fc40 24 36 fc40_rows fc40_g24
  | 25, _ => orth_of_rowOK fc40 25 36 fc40_rows fc40_g25
  | 26, _ => orth_of_rowOK fc40 26 36 fc40_rows fc40_g26
  | 27, _ => orth_of_rowOK fc40 27 36 fc40_rows fc40_g27
  | 28, _ => orth_of_rowOK fc40 28 36 fc40_rows fc40_g28
  | 29, _ => orth_of_rowOK fc40 29 36 fc40_rows fc40_g29
  | 30, _ => orth_of_rowOK fc40 30 36 fc40_rows fc40_g30
  | 31, _ => orth_of_rowOK fc40 31 36 fc40_rows fc40_g31
  | 32, _ => orth_of_rowOK fc40 32 36 fc40_rows fc40_g32
  | 33, _ => orth_of_rowOK fc40 33 36 fc40_rows fc40_g33
  | 34, _ => orth_of_rowOK fc40 34 36 fc40_rows fc40_g34
  | 35, _ => orth_of_rowOK fc40 35 36 fc40_rows fc40_g35
  | i + 36, h => absurd h (by omega)
theorem olh_40_36 : IsOLH 40 36 fc40 := ⟨fc40_len, fc40_rows, fc40_cols, fc40_orth⟩

end OLH
