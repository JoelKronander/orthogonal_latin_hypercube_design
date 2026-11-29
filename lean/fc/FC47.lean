import FC47_p0
import FC47_p1
import FC47_p2
import FC47_p3

/-! The 47-run design with 40 columns is an orthogonal Latin hypercube. -/

namespace OLH

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem fc47_cols : ∀ j, j < 40 → (col fc47 j).Perm (levels 47)
  | 0, _ => fc47_c0
  | 1, _ => fc47_c1
  | 2, _ => fc47_c2
  | 3, _ => fc47_c3
  | 4, _ => fc47_c4
  | 5, _ => fc47_c5
  | 6, _ => fc47_c6
  | 7, _ => fc47_c7
  | 8, _ => fc47_c8
  | 9, _ => fc47_c9
  | 10, _ => fc47_c10
  | 11, _ => fc47_c11
  | 12, _ => fc47_c12
  | 13, _ => fc47_c13
  | 14, _ => fc47_c14
  | 15, _ => fc47_c15
  | 16, _ => fc47_c16
  | 17, _ => fc47_c17
  | 18, _ => fc47_c18
  | 19, _ => fc47_c19
  | 20, _ => fc47_c20
  | 21, _ => fc47_c21
  | 22, _ => fc47_c22
  | 23, _ => fc47_c23
  | 24, _ => fc47_c24
  | 25, _ => fc47_c25
  | 26, _ => fc47_c26
  | 27, _ => fc47_c27
  | 28, _ => fc47_c28
  | 29, _ => fc47_c29
  | 30, _ => fc47_c30
  | 31, _ => fc47_c31
  | 32, _ => fc47_c32
  | 33, _ => fc47_c33
  | 34, _ => fc47_c34
  | 35, _ => fc47_c35
  | 36, _ => fc47_c36
  | 37, _ => fc47_c37
  | 38, _ => fc47_c38
  | 39, _ => fc47_c39
  | j + 40, h => absurd h (by omega)
theorem fc47_orth : ∀ i, i < 40 → ∀ j, j < 40 → i ≠ j → dot (col fc47 i) (col fc47 j) = 0
  | 0, _ => orth_of_rowOK fc47 0 40 fc47_rows fc47_g0
  | 1, _ => orth_of_rowOK fc47 1 40 fc47_rows fc47_g1
  | 2, _ => orth_of_rowOK fc47 2 40 fc47_rows fc47_g2
  | 3, _ => orth_of_rowOK fc47 3 40 fc47_rows fc47_g3
  | 4, _ => orth_of_rowOK fc47 4 40 fc47_rows fc47_g4
  | 5, _ => orth_of_rowOK fc47 5 40 fc47_rows fc47_g5
  | 6, _ => orth_of_rowOK fc47 6 40 fc47_rows fc47_g6
  | 7, _ => orth_of_rowOK fc47 7 40 fc47_rows fc47_g7
  | 8, _ => orth_of_rowOK fc47 8 40 fc47_rows fc47_g8
  | 9, _ => orth_of_rowOK fc47 9 40 fc47_rows fc47_g9
  | 10, _ => orth_of_rowOK fc47 10 40 fc47_rows fc47_g10
  | 11, _ => orth_of_rowOK fc47 11 40 fc47_rows fc47_g11
  | 12, _ => orth_of_rowOK fc47 12 40 fc47_rows fc47_g12
  | 13, _ => orth_of_rowOK fc47 13 40 fc47_rows fc47_g13
  | 14, _ => orth_of_rowOK fc47 14 40 fc47_rows fc47_g14
  | 15, _ => orth_of_rowOK fc47 15 40 fc47_rows fc47_g15
  | 16, _ => orth_of_rowOK fc47 16 40 fc47_rows fc47_g16
  | 17, _ => orth_of_rowOK fc47 17 40 fc47_rows fc47_g17
  | 18, _ => orth_of_rowOK fc47 18 40 fc47_rows fc47_g18
  | 19, _ => orth_of_rowOK fc47 19 40 fc47_rows fc47_g19
  | 20, _ => orth_of_rowOK fc47 20 40 fc47_rows fc47_g20
  | 21, _ => orth_of_rowOK fc47 21 40 fc47_rows fc47_g21
  | 22, _ => orth_of_rowOK fc47 22 40 fc47_rows fc47_g22
  | 23, _ => orth_of_rowOK fc47 23 40 fc47_rows fc47_g23
  | 24, _ => orth_of_rowOK fc47 24 40 fc47_rows fc47_g24
  | 25, _ => orth_of_rowOK fc47 25 40 fc47_rows fc47_g25
  | 26, _ => orth_of_rowOK fc47 26 40 fc47_rows fc47_g26
  | 27, _ => orth_of_rowOK fc47 27 40 fc47_rows fc47_g27
  | 28, _ => orth_of_rowOK fc47 28 40 fc47_rows fc47_g28
  | 29, _ => orth_of_rowOK fc47 29 40 fc47_rows fc47_g29
  | 30, _ => orth_of_rowOK fc47 30 40 fc47_rows fc47_g30
  | 31, _ => orth_of_rowOK fc47 31 40 fc47_rows fc47_g31
  | 32, _ => orth_of_rowOK fc47 32 40 fc47_rows fc47_g32
  | 33, _ => orth_of_rowOK fc47 33 40 fc47_rows fc47_g33
  | 34, _ => orth_of_rowOK fc47 34 40 fc47_rows fc47_g34
  | 35, _ => orth_of_rowOK fc47 35 40 fc47_rows fc47_g35
  | 36, _ => orth_of_rowOK fc47 36 40 fc47_rows fc47_g36
  | 37, _ => orth_of_rowOK fc47 37 40 fc47_rows fc47_g37
  | 38, _ => orth_of_rowOK fc47 38 40 fc47_rows fc47_g38
  | 39, _ => orth_of_rowOK fc47 39 40 fc47_rows fc47_g39
  | i + 40, h => absurd h (by omega)
theorem olh_47_40 : IsOLH 47 40 fc47 := ⟨fc47_len, fc47_rows, fc47_cols, fc47_orth⟩

end OLH
