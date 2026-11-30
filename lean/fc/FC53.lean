import FC53_p0
import FC53_p1
import FC53_p2
import FC53_p3
import FC53_p4

/-! The 53-run design with 44 columns is an orthogonal Latin hypercube. -/

namespace OLH

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem fc53_cols : ∀ j, j < 44 → (col fc53 j).Perm (levels 53)
  | 0, _ => fc53_c0
  | 1, _ => fc53_c1
  | 2, _ => fc53_c2
  | 3, _ => fc53_c3
  | 4, _ => fc53_c4
  | 5, _ => fc53_c5
  | 6, _ => fc53_c6
  | 7, _ => fc53_c7
  | 8, _ => fc53_c8
  | 9, _ => fc53_c9
  | 10, _ => fc53_c10
  | 11, _ => fc53_c11
  | 12, _ => fc53_c12
  | 13, _ => fc53_c13
  | 14, _ => fc53_c14
  | 15, _ => fc53_c15
  | 16, _ => fc53_c16
  | 17, _ => fc53_c17
  | 18, _ => fc53_c18
  | 19, _ => fc53_c19
  | 20, _ => fc53_c20
  | 21, _ => fc53_c21
  | 22, _ => fc53_c22
  | 23, _ => fc53_c23
  | 24, _ => fc53_c24
  | 25, _ => fc53_c25
  | 26, _ => fc53_c26
  | 27, _ => fc53_c27
  | 28, _ => fc53_c28
  | 29, _ => fc53_c29
  | 30, _ => fc53_c30
  | 31, _ => fc53_c31
  | 32, _ => fc53_c32
  | 33, _ => fc53_c33
  | 34, _ => fc53_c34
  | 35, _ => fc53_c35
  | 36, _ => fc53_c36
  | 37, _ => fc53_c37
  | 38, _ => fc53_c38
  | 39, _ => fc53_c39
  | 40, _ => fc53_c40
  | 41, _ => fc53_c41
  | 42, _ => fc53_c42
  | 43, _ => fc53_c43
  | j + 44, h => absurd h (by omega)
theorem fc53_orth : ∀ i, i < 44 → ∀ j, j < 44 → i ≠ j → dot (col fc53 i) (col fc53 j) = 0
  | 0, _ => orth_of_rowOK fc53 0 44 fc53_rows fc53_g0
  | 1, _ => orth_of_rowOK fc53 1 44 fc53_rows fc53_g1
  | 2, _ => orth_of_rowOK fc53 2 44 fc53_rows fc53_g2
  | 3, _ => orth_of_rowOK fc53 3 44 fc53_rows fc53_g3
  | 4, _ => orth_of_rowOK fc53 4 44 fc53_rows fc53_g4
  | 5, _ => orth_of_rowOK fc53 5 44 fc53_rows fc53_g5
  | 6, _ => orth_of_rowOK fc53 6 44 fc53_rows fc53_g6
  | 7, _ => orth_of_rowOK fc53 7 44 fc53_rows fc53_g7
  | 8, _ => orth_of_rowOK fc53 8 44 fc53_rows fc53_g8
  | 9, _ => orth_of_rowOK fc53 9 44 fc53_rows fc53_g9
  | 10, _ => orth_of_rowOK fc53 10 44 fc53_rows fc53_g10
  | 11, _ => orth_of_rowOK fc53 11 44 fc53_rows fc53_g11
  | 12, _ => orth_of_rowOK fc53 12 44 fc53_rows fc53_g12
  | 13, _ => orth_of_rowOK fc53 13 44 fc53_rows fc53_g13
  | 14, _ => orth_of_rowOK fc53 14 44 fc53_rows fc53_g14
  | 15, _ => orth_of_rowOK fc53 15 44 fc53_rows fc53_g15
  | 16, _ => orth_of_rowOK fc53 16 44 fc53_rows fc53_g16
  | 17, _ => orth_of_rowOK fc53 17 44 fc53_rows fc53_g17
  | 18, _ => orth_of_rowOK fc53 18 44 fc53_rows fc53_g18
  | 19, _ => orth_of_rowOK fc53 19 44 fc53_rows fc53_g19
  | 20, _ => orth_of_rowOK fc53 20 44 fc53_rows fc53_g20
  | 21, _ => orth_of_rowOK fc53 21 44 fc53_rows fc53_g21
  | 22, _ => orth_of_rowOK fc53 22 44 fc53_rows fc53_g22
  | 23, _ => orth_of_rowOK fc53 23 44 fc53_rows fc53_g23
  | 24, _ => orth_of_rowOK fc53 24 44 fc53_rows fc53_g24
  | 25, _ => orth_of_rowOK fc53 25 44 fc53_rows fc53_g25
  | 26, _ => orth_of_rowOK fc53 26 44 fc53_rows fc53_g26
  | 27, _ => orth_of_rowOK fc53 27 44 fc53_rows fc53_g27
  | 28, _ => orth_of_rowOK fc53 28 44 fc53_rows fc53_g28
  | 29, _ => orth_of_rowOK fc53 29 44 fc53_rows fc53_g29
  | 30, _ => orth_of_rowOK fc53 30 44 fc53_rows fc53_g30
  | 31, _ => orth_of_rowOK fc53 31 44 fc53_rows fc53_g31
  | 32, _ => orth_of_rowOK fc53 32 44 fc53_rows fc53_g32
  | 33, _ => orth_of_rowOK fc53 33 44 fc53_rows fc53_g33
  | 34, _ => orth_of_rowOK fc53 34 44 fc53_rows fc53_g34
  | 35, _ => orth_of_rowOK fc53 35 44 fc53_rows fc53_g35
  | 36, _ => orth_of_rowOK fc53 36 44 fc53_rows fc53_g36
  | 37, _ => orth_of_rowOK fc53 37 44 fc53_rows fc53_g37
  | 38, _ => orth_of_rowOK fc53 38 44 fc53_rows fc53_g38
  | 39, _ => orth_of_rowOK fc53 39 44 fc53_rows fc53_g39
  | 40, _ => orth_of_rowOK fc53 40 44 fc53_rows fc53_g40
  | 41, _ => orth_of_rowOK fc53 41 44 fc53_rows fc53_g41
  | 42, _ => orth_of_rowOK fc53 42 44 fc53_rows fc53_g42
  | 43, _ => orth_of_rowOK fc53 43 44 fc53_rows fc53_g43
  | i + 44, h => absurd h (by omega)
theorem olh_53_44 : IsOLH 53 44 fc53 := ⟨fc53_len, fc53_rows, fc53_cols, fc53_orth⟩

end OLH
