import FC59_p0
import FC59_p1
import FC59_p2
import FC59_p3
import FC59_p4

/-! The 59-run design with 48 columns is an orthogonal Latin hypercube. -/

namespace OLH

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem fc59_cols : ∀ j, j < 48 → (col fc59 j).Perm (levels 59)
  | 0, _ => fc59_c0
  | 1, _ => fc59_c1
  | 2, _ => fc59_c2
  | 3, _ => fc59_c3
  | 4, _ => fc59_c4
  | 5, _ => fc59_c5
  | 6, _ => fc59_c6
  | 7, _ => fc59_c7
  | 8, _ => fc59_c8
  | 9, _ => fc59_c9
  | 10, _ => fc59_c10
  | 11, _ => fc59_c11
  | 12, _ => fc59_c12
  | 13, _ => fc59_c13
  | 14, _ => fc59_c14
  | 15, _ => fc59_c15
  | 16, _ => fc59_c16
  | 17, _ => fc59_c17
  | 18, _ => fc59_c18
  | 19, _ => fc59_c19
  | 20, _ => fc59_c20
  | 21, _ => fc59_c21
  | 22, _ => fc59_c22
  | 23, _ => fc59_c23
  | 24, _ => fc59_c24
  | 25, _ => fc59_c25
  | 26, _ => fc59_c26
  | 27, _ => fc59_c27
  | 28, _ => fc59_c28
  | 29, _ => fc59_c29
  | 30, _ => fc59_c30
  | 31, _ => fc59_c31
  | 32, _ => fc59_c32
  | 33, _ => fc59_c33
  | 34, _ => fc59_c34
  | 35, _ => fc59_c35
  | 36, _ => fc59_c36
  | 37, _ => fc59_c37
  | 38, _ => fc59_c38
  | 39, _ => fc59_c39
  | 40, _ => fc59_c40
  | 41, _ => fc59_c41
  | 42, _ => fc59_c42
  | 43, _ => fc59_c43
  | 44, _ => fc59_c44
  | 45, _ => fc59_c45
  | 46, _ => fc59_c46
  | 47, _ => fc59_c47
  | j + 48, h => absurd h (by omega)
theorem fc59_orth : ∀ i, i < 48 → ∀ j, j < 48 → i ≠ j → dot (col fc59 i) (col fc59 j) = 0
  | 0, _ => orth_of_rowOK fc59 0 48 fc59_rows fc59_g0
  | 1, _ => orth_of_rowOK fc59 1 48 fc59_rows fc59_g1
  | 2, _ => orth_of_rowOK fc59 2 48 fc59_rows fc59_g2
  | 3, _ => orth_of_rowOK fc59 3 48 fc59_rows fc59_g3
  | 4, _ => orth_of_rowOK fc59 4 48 fc59_rows fc59_g4
  | 5, _ => orth_of_rowOK fc59 5 48 fc59_rows fc59_g5
  | 6, _ => orth_of_rowOK fc59 6 48 fc59_rows fc59_g6
  | 7, _ => orth_of_rowOK fc59 7 48 fc59_rows fc59_g7
  | 8, _ => orth_of_rowOK fc59 8 48 fc59_rows fc59_g8
  | 9, _ => orth_of_rowOK fc59 9 48 fc59_rows fc59_g9
  | 10, _ => orth_of_rowOK fc59 10 48 fc59_rows fc59_g10
  | 11, _ => orth_of_rowOK fc59 11 48 fc59_rows fc59_g11
  | 12, _ => orth_of_rowOK fc59 12 48 fc59_rows fc59_g12
  | 13, _ => orth_of_rowOK fc59 13 48 fc59_rows fc59_g13
  | 14, _ => orth_of_rowOK fc59 14 48 fc59_rows fc59_g14
  | 15, _ => orth_of_rowOK fc59 15 48 fc59_rows fc59_g15
  | 16, _ => orth_of_rowOK fc59 16 48 fc59_rows fc59_g16
  | 17, _ => orth_of_rowOK fc59 17 48 fc59_rows fc59_g17
  | 18, _ => orth_of_rowOK fc59 18 48 fc59_rows fc59_g18
  | 19, _ => orth_of_rowOK fc59 19 48 fc59_rows fc59_g19
  | 20, _ => orth_of_rowOK fc59 20 48 fc59_rows fc59_g20
  | 21, _ => orth_of_rowOK fc59 21 48 fc59_rows fc59_g21
  | 22, _ => orth_of_rowOK fc59 22 48 fc59_rows fc59_g22
  | 23, _ => orth_of_rowOK fc59 23 48 fc59_rows fc59_g23
  | 24, _ => orth_of_rowOK fc59 24 48 fc59_rows fc59_g24
  | 25, _ => orth_of_rowOK fc59 25 48 fc59_rows fc59_g25
  | 26, _ => orth_of_rowOK fc59 26 48 fc59_rows fc59_g26
  | 27, _ => orth_of_rowOK fc59 27 48 fc59_rows fc59_g27
  | 28, _ => orth_of_rowOK fc59 28 48 fc59_rows fc59_g28
  | 29, _ => orth_of_rowOK fc59 29 48 fc59_rows fc59_g29
  | 30, _ => orth_of_rowOK fc59 30 48 fc59_rows fc59_g30
  | 31, _ => orth_of_rowOK fc59 31 48 fc59_rows fc59_g31
  | 32, _ => orth_of_rowOK fc59 32 48 fc59_rows fc59_g32
  | 33, _ => orth_of_rowOK fc59 33 48 fc59_rows fc59_g33
  | 34, _ => orth_of_rowOK fc59 34 48 fc59_rows fc59_g34
  | 35, _ => orth_of_rowOK fc59 35 48 fc59_rows fc59_g35
  | 36, _ => orth_of_rowOK fc59 36 48 fc59_rows fc59_g36
  | 37, _ => orth_of_rowOK fc59 37 48 fc59_rows fc59_g37
  | 38, _ => orth_of_rowOK fc59 38 48 fc59_rows fc59_g38
  | 39, _ => orth_of_rowOK fc59 39 48 fc59_rows fc59_g39
  | 40, _ => orth_of_rowOK fc59 40 48 fc59_rows fc59_g40
  | 41, _ => orth_of_rowOK fc59 41 48 fc59_rows fc59_g41
  | 42, _ => orth_of_rowOK fc59 42 48 fc59_rows fc59_g42
  | 43, _ => orth_of_rowOK fc59 43 48 fc59_rows fc59_g43
  | 44, _ => orth_of_rowOK fc59 44 48 fc59_rows fc59_g44
  | 45, _ => orth_of_rowOK fc59 45 48 fc59_rows fc59_g45
  | 46, _ => orth_of_rowOK fc59 46 48 fc59_rows fc59_g46
  | 47, _ => orth_of_rowOK fc59 47 48 fc59_rows fc59_g47
  | i + 48, h => absurd h (by omega)
theorem olh_59_48 : IsOLH 59 48 fc59 := ⟨fc59_len, fc59_rows, fc59_cols, fc59_orth⟩

end OLH
