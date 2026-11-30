import FC51_p0
import FC51_p1
import FC51_p2
import FC51_p3
import FC51_p4

/-! The 51-run design with 44 columns is an orthogonal Latin hypercube. -/

namespace OLH

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem fc51_cols : ∀ j, j < 44 → (col fc51 j).Perm (levels 51)
  | 0, _ => fc51_c0
  | 1, _ => fc51_c1
  | 2, _ => fc51_c2
  | 3, _ => fc51_c3
  | 4, _ => fc51_c4
  | 5, _ => fc51_c5
  | 6, _ => fc51_c6
  | 7, _ => fc51_c7
  | 8, _ => fc51_c8
  | 9, _ => fc51_c9
  | 10, _ => fc51_c10
  | 11, _ => fc51_c11
  | 12, _ => fc51_c12
  | 13, _ => fc51_c13
  | 14, _ => fc51_c14
  | 15, _ => fc51_c15
  | 16, _ => fc51_c16
  | 17, _ => fc51_c17
  | 18, _ => fc51_c18
  | 19, _ => fc51_c19
  | 20, _ => fc51_c20
  | 21, _ => fc51_c21
  | 22, _ => fc51_c22
  | 23, _ => fc51_c23
  | 24, _ => fc51_c24
  | 25, _ => fc51_c25
  | 26, _ => fc51_c26
  | 27, _ => fc51_c27
  | 28, _ => fc51_c28
  | 29, _ => fc51_c29
  | 30, _ => fc51_c30
  | 31, _ => fc51_c31
  | 32, _ => fc51_c32
  | 33, _ => fc51_c33
  | 34, _ => fc51_c34
  | 35, _ => fc51_c35
  | 36, _ => fc51_c36
  | 37, _ => fc51_c37
  | 38, _ => fc51_c38
  | 39, _ => fc51_c39
  | 40, _ => fc51_c40
  | 41, _ => fc51_c41
  | 42, _ => fc51_c42
  | 43, _ => fc51_c43
  | j + 44, h => absurd h (by omega)
theorem fc51_orth : ∀ i, i < 44 → ∀ j, j < 44 → i ≠ j → dot (col fc51 i) (col fc51 j) = 0
  | 0, _ => orth_of_rowOK fc51 0 44 fc51_rows fc51_g0
  | 1, _ => orth_of_rowOK fc51 1 44 fc51_rows fc51_g1
  | 2, _ => orth_of_rowOK fc51 2 44 fc51_rows fc51_g2
  | 3, _ => orth_of_rowOK fc51 3 44 fc51_rows fc51_g3
  | 4, _ => orth_of_rowOK fc51 4 44 fc51_rows fc51_g4
  | 5, _ => orth_of_rowOK fc51 5 44 fc51_rows fc51_g5
  | 6, _ => orth_of_rowOK fc51 6 44 fc51_rows fc51_g6
  | 7, _ => orth_of_rowOK fc51 7 44 fc51_rows fc51_g7
  | 8, _ => orth_of_rowOK fc51 8 44 fc51_rows fc51_g8
  | 9, _ => orth_of_rowOK fc51 9 44 fc51_rows fc51_g9
  | 10, _ => orth_of_rowOK fc51 10 44 fc51_rows fc51_g10
  | 11, _ => orth_of_rowOK fc51 11 44 fc51_rows fc51_g11
  | 12, _ => orth_of_rowOK fc51 12 44 fc51_rows fc51_g12
  | 13, _ => orth_of_rowOK fc51 13 44 fc51_rows fc51_g13
  | 14, _ => orth_of_rowOK fc51 14 44 fc51_rows fc51_g14
  | 15, _ => orth_of_rowOK fc51 15 44 fc51_rows fc51_g15
  | 16, _ => orth_of_rowOK fc51 16 44 fc51_rows fc51_g16
  | 17, _ => orth_of_rowOK fc51 17 44 fc51_rows fc51_g17
  | 18, _ => orth_of_rowOK fc51 18 44 fc51_rows fc51_g18
  | 19, _ => orth_of_rowOK fc51 19 44 fc51_rows fc51_g19
  | 20, _ => orth_of_rowOK fc51 20 44 fc51_rows fc51_g20
  | 21, _ => orth_of_rowOK fc51 21 44 fc51_rows fc51_g21
  | 22, _ => orth_of_rowOK fc51 22 44 fc51_rows fc51_g22
  | 23, _ => orth_of_rowOK fc51 23 44 fc51_rows fc51_g23
  | 24, _ => orth_of_rowOK fc51 24 44 fc51_rows fc51_g24
  | 25, _ => orth_of_rowOK fc51 25 44 fc51_rows fc51_g25
  | 26, _ => orth_of_rowOK fc51 26 44 fc51_rows fc51_g26
  | 27, _ => orth_of_rowOK fc51 27 44 fc51_rows fc51_g27
  | 28, _ => orth_of_rowOK fc51 28 44 fc51_rows fc51_g28
  | 29, _ => orth_of_rowOK fc51 29 44 fc51_rows fc51_g29
  | 30, _ => orth_of_rowOK fc51 30 44 fc51_rows fc51_g30
  | 31, _ => orth_of_rowOK fc51 31 44 fc51_rows fc51_g31
  | 32, _ => orth_of_rowOK fc51 32 44 fc51_rows fc51_g32
  | 33, _ => orth_of_rowOK fc51 33 44 fc51_rows fc51_g33
  | 34, _ => orth_of_rowOK fc51 34 44 fc51_rows fc51_g34
  | 35, _ => orth_of_rowOK fc51 35 44 fc51_rows fc51_g35
  | 36, _ => orth_of_rowOK fc51 36 44 fc51_rows fc51_g36
  | 37, _ => orth_of_rowOK fc51 37 44 fc51_rows fc51_g37
  | 38, _ => orth_of_rowOK fc51 38 44 fc51_rows fc51_g38
  | 39, _ => orth_of_rowOK fc51 39 44 fc51_rows fc51_g39
  | 40, _ => orth_of_rowOK fc51 40 44 fc51_rows fc51_g40
  | 41, _ => orth_of_rowOK fc51 41 44 fc51_rows fc51_g41
  | 42, _ => orth_of_rowOK fc51 42 44 fc51_rows fc51_g42
  | 43, _ => orth_of_rowOK fc51 43 44 fc51_rows fc51_g43
  | i + 44, h => absurd h (by omega)
theorem olh_51_44 : IsOLH 51 44 fc51 := ⟨fc51_len, fc51_rows, fc51_cols, fc51_orth⟩

end OLH
