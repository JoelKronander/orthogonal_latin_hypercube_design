import FC52_p0
import FC52_p1
import FC52_p2
import FC52_p3
import FC52_p4

/-! The 52-run design with 48 columns is an orthogonal Latin hypercube. -/

namespace OLH

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem fc52_cols : ∀ j, j < 48 → (col fc52 j).Perm (levels 52)
  | 0, _ => fc52_c0
  | 1, _ => fc52_c1
  | 2, _ => fc52_c2
  | 3, _ => fc52_c3
  | 4, _ => fc52_c4
  | 5, _ => fc52_c5
  | 6, _ => fc52_c6
  | 7, _ => fc52_c7
  | 8, _ => fc52_c8
  | 9, _ => fc52_c9
  | 10, _ => fc52_c10
  | 11, _ => fc52_c11
  | 12, _ => fc52_c12
  | 13, _ => fc52_c13
  | 14, _ => fc52_c14
  | 15, _ => fc52_c15
  | 16, _ => fc52_c16
  | 17, _ => fc52_c17
  | 18, _ => fc52_c18
  | 19, _ => fc52_c19
  | 20, _ => fc52_c20
  | 21, _ => fc52_c21
  | 22, _ => fc52_c22
  | 23, _ => fc52_c23
  | 24, _ => fc52_c24
  | 25, _ => fc52_c25
  | 26, _ => fc52_c26
  | 27, _ => fc52_c27
  | 28, _ => fc52_c28
  | 29, _ => fc52_c29
  | 30, _ => fc52_c30
  | 31, _ => fc52_c31
  | 32, _ => fc52_c32
  | 33, _ => fc52_c33
  | 34, _ => fc52_c34
  | 35, _ => fc52_c35
  | 36, _ => fc52_c36
  | 37, _ => fc52_c37
  | 38, _ => fc52_c38
  | 39, _ => fc52_c39
  | 40, _ => fc52_c40
  | 41, _ => fc52_c41
  | 42, _ => fc52_c42
  | 43, _ => fc52_c43
  | 44, _ => fc52_c44
  | 45, _ => fc52_c45
  | 46, _ => fc52_c46
  | 47, _ => fc52_c47
  | j + 48, h => absurd h (by omega)
theorem fc52_orth : ∀ i, i < 48 → ∀ j, j < 48 → i ≠ j → dot (col fc52 i) (col fc52 j) = 0
  | 0, _ => orth_of_rowOK fc52 0 48 fc52_rows fc52_g0
  | 1, _ => orth_of_rowOK fc52 1 48 fc52_rows fc52_g1
  | 2, _ => orth_of_rowOK fc52 2 48 fc52_rows fc52_g2
  | 3, _ => orth_of_rowOK fc52 3 48 fc52_rows fc52_g3
  | 4, _ => orth_of_rowOK fc52 4 48 fc52_rows fc52_g4
  | 5, _ => orth_of_rowOK fc52 5 48 fc52_rows fc52_g5
  | 6, _ => orth_of_rowOK fc52 6 48 fc52_rows fc52_g6
  | 7, _ => orth_of_rowOK fc52 7 48 fc52_rows fc52_g7
  | 8, _ => orth_of_rowOK fc52 8 48 fc52_rows fc52_g8
  | 9, _ => orth_of_rowOK fc52 9 48 fc52_rows fc52_g9
  | 10, _ => orth_of_rowOK fc52 10 48 fc52_rows fc52_g10
  | 11, _ => orth_of_rowOK fc52 11 48 fc52_rows fc52_g11
  | 12, _ => orth_of_rowOK fc52 12 48 fc52_rows fc52_g12
  | 13, _ => orth_of_rowOK fc52 13 48 fc52_rows fc52_g13
  | 14, _ => orth_of_rowOK fc52 14 48 fc52_rows fc52_g14
  | 15, _ => orth_of_rowOK fc52 15 48 fc52_rows fc52_g15
  | 16, _ => orth_of_rowOK fc52 16 48 fc52_rows fc52_g16
  | 17, _ => orth_of_rowOK fc52 17 48 fc52_rows fc52_g17
  | 18, _ => orth_of_rowOK fc52 18 48 fc52_rows fc52_g18
  | 19, _ => orth_of_rowOK fc52 19 48 fc52_rows fc52_g19
  | 20, _ => orth_of_rowOK fc52 20 48 fc52_rows fc52_g20
  | 21, _ => orth_of_rowOK fc52 21 48 fc52_rows fc52_g21
  | 22, _ => orth_of_rowOK fc52 22 48 fc52_rows fc52_g22
  | 23, _ => orth_of_rowOK fc52 23 48 fc52_rows fc52_g23
  | 24, _ => orth_of_rowOK fc52 24 48 fc52_rows fc52_g24
  | 25, _ => orth_of_rowOK fc52 25 48 fc52_rows fc52_g25
  | 26, _ => orth_of_rowOK fc52 26 48 fc52_rows fc52_g26
  | 27, _ => orth_of_rowOK fc52 27 48 fc52_rows fc52_g27
  | 28, _ => orth_of_rowOK fc52 28 48 fc52_rows fc52_g28
  | 29, _ => orth_of_rowOK fc52 29 48 fc52_rows fc52_g29
  | 30, _ => orth_of_rowOK fc52 30 48 fc52_rows fc52_g30
  | 31, _ => orth_of_rowOK fc52 31 48 fc52_rows fc52_g31
  | 32, _ => orth_of_rowOK fc52 32 48 fc52_rows fc52_g32
  | 33, _ => orth_of_rowOK fc52 33 48 fc52_rows fc52_g33
  | 34, _ => orth_of_rowOK fc52 34 48 fc52_rows fc52_g34
  | 35, _ => orth_of_rowOK fc52 35 48 fc52_rows fc52_g35
  | 36, _ => orth_of_rowOK fc52 36 48 fc52_rows fc52_g36
  | 37, _ => orth_of_rowOK fc52 37 48 fc52_rows fc52_g37
  | 38, _ => orth_of_rowOK fc52 38 48 fc52_rows fc52_g38
  | 39, _ => orth_of_rowOK fc52 39 48 fc52_rows fc52_g39
  | 40, _ => orth_of_rowOK fc52 40 48 fc52_rows fc52_g40
  | 41, _ => orth_of_rowOK fc52 41 48 fc52_rows fc52_g41
  | 42, _ => orth_of_rowOK fc52 42 48 fc52_rows fc52_g42
  | 43, _ => orth_of_rowOK fc52 43 48 fc52_rows fc52_g43
  | 44, _ => orth_of_rowOK fc52 44 48 fc52_rows fc52_g44
  | 45, _ => orth_of_rowOK fc52 45 48 fc52_rows fc52_g45
  | 46, _ => orth_of_rowOK fc52 46 48 fc52_rows fc52_g46
  | 47, _ => orth_of_rowOK fc52 47 48 fc52_rows fc52_g47
  | i + 48, h => absurd h (by omega)
theorem olh_52_48 : IsOLH 52 48 fc52 := ⟨fc52_len, fc52_rows, fc52_cols, fc52_orth⟩

end OLH
