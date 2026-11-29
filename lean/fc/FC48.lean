import FC48_p0
import FC48_p1
import FC48_p2
import FC48_p3

/-! The 48-run design with 40 columns is an orthogonal Latin hypercube. -/

namespace OLH

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem fc48_cols : ∀ j, j < 40 → (col fc48 j).Perm (levels 48)
  | 0, _ => fc48_c0
  | 1, _ => fc48_c1
  | 2, _ => fc48_c2
  | 3, _ => fc48_c3
  | 4, _ => fc48_c4
  | 5, _ => fc48_c5
  | 6, _ => fc48_c6
  | 7, _ => fc48_c7
  | 8, _ => fc48_c8
  | 9, _ => fc48_c9
  | 10, _ => fc48_c10
  | 11, _ => fc48_c11
  | 12, _ => fc48_c12
  | 13, _ => fc48_c13
  | 14, _ => fc48_c14
  | 15, _ => fc48_c15
  | 16, _ => fc48_c16
  | 17, _ => fc48_c17
  | 18, _ => fc48_c18
  | 19, _ => fc48_c19
  | 20, _ => fc48_c20
  | 21, _ => fc48_c21
  | 22, _ => fc48_c22
  | 23, _ => fc48_c23
  | 24, _ => fc48_c24
  | 25, _ => fc48_c25
  | 26, _ => fc48_c26
  | 27, _ => fc48_c27
  | 28, _ => fc48_c28
  | 29, _ => fc48_c29
  | 30, _ => fc48_c30
  | 31, _ => fc48_c31
  | 32, _ => fc48_c32
  | 33, _ => fc48_c33
  | 34, _ => fc48_c34
  | 35, _ => fc48_c35
  | 36, _ => fc48_c36
  | 37, _ => fc48_c37
  | 38, _ => fc48_c38
  | 39, _ => fc48_c39
  | j + 40, h => absurd h (by omega)
theorem fc48_orth : ∀ i, i < 40 → ∀ j, j < 40 → i ≠ j → dot (col fc48 i) (col fc48 j) = 0
  | 0, _ => orth_of_rowOK fc48 0 40 fc48_rows fc48_g0
  | 1, _ => orth_of_rowOK fc48 1 40 fc48_rows fc48_g1
  | 2, _ => orth_of_rowOK fc48 2 40 fc48_rows fc48_g2
  | 3, _ => orth_of_rowOK fc48 3 40 fc48_rows fc48_g3
  | 4, _ => orth_of_rowOK fc48 4 40 fc48_rows fc48_g4
  | 5, _ => orth_of_rowOK fc48 5 40 fc48_rows fc48_g5
  | 6, _ => orth_of_rowOK fc48 6 40 fc48_rows fc48_g6
  | 7, _ => orth_of_rowOK fc48 7 40 fc48_rows fc48_g7
  | 8, _ => orth_of_rowOK fc48 8 40 fc48_rows fc48_g8
  | 9, _ => orth_of_rowOK fc48 9 40 fc48_rows fc48_g9
  | 10, _ => orth_of_rowOK fc48 10 40 fc48_rows fc48_g10
  | 11, _ => orth_of_rowOK fc48 11 40 fc48_rows fc48_g11
  | 12, _ => orth_of_rowOK fc48 12 40 fc48_rows fc48_g12
  | 13, _ => orth_of_rowOK fc48 13 40 fc48_rows fc48_g13
  | 14, _ => orth_of_rowOK fc48 14 40 fc48_rows fc48_g14
  | 15, _ => orth_of_rowOK fc48 15 40 fc48_rows fc48_g15
  | 16, _ => orth_of_rowOK fc48 16 40 fc48_rows fc48_g16
  | 17, _ => orth_of_rowOK fc48 17 40 fc48_rows fc48_g17
  | 18, _ => orth_of_rowOK fc48 18 40 fc48_rows fc48_g18
  | 19, _ => orth_of_rowOK fc48 19 40 fc48_rows fc48_g19
  | 20, _ => orth_of_rowOK fc48 20 40 fc48_rows fc48_g20
  | 21, _ => orth_of_rowOK fc48 21 40 fc48_rows fc48_g21
  | 22, _ => orth_of_rowOK fc48 22 40 fc48_rows fc48_g22
  | 23, _ => orth_of_rowOK fc48 23 40 fc48_rows fc48_g23
  | 24, _ => orth_of_rowOK fc48 24 40 fc48_rows fc48_g24
  | 25, _ => orth_of_rowOK fc48 25 40 fc48_rows fc48_g25
  | 26, _ => orth_of_rowOK fc48 26 40 fc48_rows fc48_g26
  | 27, _ => orth_of_rowOK fc48 27 40 fc48_rows fc48_g27
  | 28, _ => orth_of_rowOK fc48 28 40 fc48_rows fc48_g28
  | 29, _ => orth_of_rowOK fc48 29 40 fc48_rows fc48_g29
  | 30, _ => orth_of_rowOK fc48 30 40 fc48_rows fc48_g30
  | 31, _ => orth_of_rowOK fc48 31 40 fc48_rows fc48_g31
  | 32, _ => orth_of_rowOK fc48 32 40 fc48_rows fc48_g32
  | 33, _ => orth_of_rowOK fc48 33 40 fc48_rows fc48_g33
  | 34, _ => orth_of_rowOK fc48 34 40 fc48_rows fc48_g34
  | 35, _ => orth_of_rowOK fc48 35 40 fc48_rows fc48_g35
  | 36, _ => orth_of_rowOK fc48 36 40 fc48_rows fc48_g36
  | 37, _ => orth_of_rowOK fc48 37 40 fc48_rows fc48_g37
  | 38, _ => orth_of_rowOK fc48 38 40 fc48_rows fc48_g38
  | 39, _ => orth_of_rowOK fc48 39 40 fc48_rows fc48_g39
  | i + 40, h => absurd h (by omega)
theorem olh_48_40 : IsOLH 48 40 fc48 := ⟨fc48_len, fc48_rows, fc48_cols, fc48_orth⟩

end OLH
