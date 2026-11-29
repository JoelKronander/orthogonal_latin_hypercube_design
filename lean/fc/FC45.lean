import FC45_p0
import FC45_p1
import FC45_p2
import FC45_p3

/-! The 45-run design with 36 columns is an orthogonal Latin hypercube. -/

namespace OLH

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem fc45_cols : ∀ j, j < 36 → (col fc45 j).Perm (levels 45)
  | 0, _ => fc45_c0
  | 1, _ => fc45_c1
  | 2, _ => fc45_c2
  | 3, _ => fc45_c3
  | 4, _ => fc45_c4
  | 5, _ => fc45_c5
  | 6, _ => fc45_c6
  | 7, _ => fc45_c7
  | 8, _ => fc45_c8
  | 9, _ => fc45_c9
  | 10, _ => fc45_c10
  | 11, _ => fc45_c11
  | 12, _ => fc45_c12
  | 13, _ => fc45_c13
  | 14, _ => fc45_c14
  | 15, _ => fc45_c15
  | 16, _ => fc45_c16
  | 17, _ => fc45_c17
  | 18, _ => fc45_c18
  | 19, _ => fc45_c19
  | 20, _ => fc45_c20
  | 21, _ => fc45_c21
  | 22, _ => fc45_c22
  | 23, _ => fc45_c23
  | 24, _ => fc45_c24
  | 25, _ => fc45_c25
  | 26, _ => fc45_c26
  | 27, _ => fc45_c27
  | 28, _ => fc45_c28
  | 29, _ => fc45_c29
  | 30, _ => fc45_c30
  | 31, _ => fc45_c31
  | 32, _ => fc45_c32
  | 33, _ => fc45_c33
  | 34, _ => fc45_c34
  | 35, _ => fc45_c35
  | j + 36, h => absurd h (by omega)
theorem fc45_orth : ∀ i, i < 36 → ∀ j, j < 36 → i ≠ j → dot (col fc45 i) (col fc45 j) = 0
  | 0, _ => orth_of_rowOK fc45 0 36 fc45_rows fc45_g0
  | 1, _ => orth_of_rowOK fc45 1 36 fc45_rows fc45_g1
  | 2, _ => orth_of_rowOK fc45 2 36 fc45_rows fc45_g2
  | 3, _ => orth_of_rowOK fc45 3 36 fc45_rows fc45_g3
  | 4, _ => orth_of_rowOK fc45 4 36 fc45_rows fc45_g4
  | 5, _ => orth_of_rowOK fc45 5 36 fc45_rows fc45_g5
  | 6, _ => orth_of_rowOK fc45 6 36 fc45_rows fc45_g6
  | 7, _ => orth_of_rowOK fc45 7 36 fc45_rows fc45_g7
  | 8, _ => orth_of_rowOK fc45 8 36 fc45_rows fc45_g8
  | 9, _ => orth_of_rowOK fc45 9 36 fc45_rows fc45_g9
  | 10, _ => orth_of_rowOK fc45 10 36 fc45_rows fc45_g10
  | 11, _ => orth_of_rowOK fc45 11 36 fc45_rows fc45_g11
  | 12, _ => orth_of_rowOK fc45 12 36 fc45_rows fc45_g12
  | 13, _ => orth_of_rowOK fc45 13 36 fc45_rows fc45_g13
  | 14, _ => orth_of_rowOK fc45 14 36 fc45_rows fc45_g14
  | 15, _ => orth_of_rowOK fc45 15 36 fc45_rows fc45_g15
  | 16, _ => orth_of_rowOK fc45 16 36 fc45_rows fc45_g16
  | 17, _ => orth_of_rowOK fc45 17 36 fc45_rows fc45_g17
  | 18, _ => orth_of_rowOK fc45 18 36 fc45_rows fc45_g18
  | 19, _ => orth_of_rowOK fc45 19 36 fc45_rows fc45_g19
  | 20, _ => orth_of_rowOK fc45 20 36 fc45_rows fc45_g20
  | 21, _ => orth_of_rowOK fc45 21 36 fc45_rows fc45_g21
  | 22, _ => orth_of_rowOK fc45 22 36 fc45_rows fc45_g22
  | 23, _ => orth_of_rowOK fc45 23 36 fc45_rows fc45_g23
  | 24, _ => orth_of_rowOK fc45 24 36 fc45_rows fc45_g24
  | 25, _ => orth_of_rowOK fc45 25 36 fc45_rows fc45_g25
  | 26, _ => orth_of_rowOK fc45 26 36 fc45_rows fc45_g26
  | 27, _ => orth_of_rowOK fc45 27 36 fc45_rows fc45_g27
  | 28, _ => orth_of_rowOK fc45 28 36 fc45_rows fc45_g28
  | 29, _ => orth_of_rowOK fc45 29 36 fc45_rows fc45_g29
  | 30, _ => orth_of_rowOK fc45 30 36 fc45_rows fc45_g30
  | 31, _ => orth_of_rowOK fc45 31 36 fc45_rows fc45_g31
  | 32, _ => orth_of_rowOK fc45 32 36 fc45_rows fc45_g32
  | 33, _ => orth_of_rowOK fc45 33 36 fc45_rows fc45_g33
  | 34, _ => orth_of_rowOK fc45 34 36 fc45_rows fc45_g34
  | 35, _ => orth_of_rowOK fc45 35 36 fc45_rows fc45_g35
  | i + 36, h => absurd h (by omega)
theorem olh_45_36 : IsOLH 45 36 fc45 := ⟨fc45_len, fc45_rows, fc45_cols, fc45_orth⟩

end OLH
