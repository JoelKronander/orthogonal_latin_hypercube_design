import FC56_p0
import FC56_p1
import FC56_p2
import FC56_p3
import FC56_p4
import FC56_p5

/-! The 56-run design with 52 columns is an orthogonal Latin hypercube. -/

namespace OLH

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem fc56_cols : ∀ j, j < 52 → (col fc56 j).Perm (levels 56)
  | 0, _ => fc56_c0
  | 1, _ => fc56_c1
  | 2, _ => fc56_c2
  | 3, _ => fc56_c3
  | 4, _ => fc56_c4
  | 5, _ => fc56_c5
  | 6, _ => fc56_c6
  | 7, _ => fc56_c7
  | 8, _ => fc56_c8
  | 9, _ => fc56_c9
  | 10, _ => fc56_c10
  | 11, _ => fc56_c11
  | 12, _ => fc56_c12
  | 13, _ => fc56_c13
  | 14, _ => fc56_c14
  | 15, _ => fc56_c15
  | 16, _ => fc56_c16
  | 17, _ => fc56_c17
  | 18, _ => fc56_c18
  | 19, _ => fc56_c19
  | 20, _ => fc56_c20
  | 21, _ => fc56_c21
  | 22, _ => fc56_c22
  | 23, _ => fc56_c23
  | 24, _ => fc56_c24
  | 25, _ => fc56_c25
  | 26, _ => fc56_c26
  | 27, _ => fc56_c27
  | 28, _ => fc56_c28
  | 29, _ => fc56_c29
  | 30, _ => fc56_c30
  | 31, _ => fc56_c31
  | 32, _ => fc56_c32
  | 33, _ => fc56_c33
  | 34, _ => fc56_c34
  | 35, _ => fc56_c35
  | 36, _ => fc56_c36
  | 37, _ => fc56_c37
  | 38, _ => fc56_c38
  | 39, _ => fc56_c39
  | 40, _ => fc56_c40
  | 41, _ => fc56_c41
  | 42, _ => fc56_c42
  | 43, _ => fc56_c43
  | 44, _ => fc56_c44
  | 45, _ => fc56_c45
  | 46, _ => fc56_c46
  | 47, _ => fc56_c47
  | 48, _ => fc56_c48
  | 49, _ => fc56_c49
  | 50, _ => fc56_c50
  | 51, _ => fc56_c51
  | j + 52, h => absurd h (by omega)
theorem fc56_orth : ∀ i, i < 52 → ∀ j, j < 52 → i ≠ j → dot (col fc56 i) (col fc56 j) = 0
  | 0, _ => orth_of_rowOK fc56 0 52 fc56_rows fc56_g0
  | 1, _ => orth_of_rowOK fc56 1 52 fc56_rows fc56_g1
  | 2, _ => orth_of_rowOK fc56 2 52 fc56_rows fc56_g2
  | 3, _ => orth_of_rowOK fc56 3 52 fc56_rows fc56_g3
  | 4, _ => orth_of_rowOK fc56 4 52 fc56_rows fc56_g4
  | 5, _ => orth_of_rowOK fc56 5 52 fc56_rows fc56_g5
  | 6, _ => orth_of_rowOK fc56 6 52 fc56_rows fc56_g6
  | 7, _ => orth_of_rowOK fc56 7 52 fc56_rows fc56_g7
  | 8, _ => orth_of_rowOK fc56 8 52 fc56_rows fc56_g8
  | 9, _ => orth_of_rowOK fc56 9 52 fc56_rows fc56_g9
  | 10, _ => orth_of_rowOK fc56 10 52 fc56_rows fc56_g10
  | 11, _ => orth_of_rowOK fc56 11 52 fc56_rows fc56_g11
  | 12, _ => orth_of_rowOK fc56 12 52 fc56_rows fc56_g12
  | 13, _ => orth_of_rowOK fc56 13 52 fc56_rows fc56_g13
  | 14, _ => orth_of_rowOK fc56 14 52 fc56_rows fc56_g14
  | 15, _ => orth_of_rowOK fc56 15 52 fc56_rows fc56_g15
  | 16, _ => orth_of_rowOK fc56 16 52 fc56_rows fc56_g16
  | 17, _ => orth_of_rowOK fc56 17 52 fc56_rows fc56_g17
  | 18, _ => orth_of_rowOK fc56 18 52 fc56_rows fc56_g18
  | 19, _ => orth_of_rowOK fc56 19 52 fc56_rows fc56_g19
  | 20, _ => orth_of_rowOK fc56 20 52 fc56_rows fc56_g20
  | 21, _ => orth_of_rowOK fc56 21 52 fc56_rows fc56_g21
  | 22, _ => orth_of_rowOK fc56 22 52 fc56_rows fc56_g22
  | 23, _ => orth_of_rowOK fc56 23 52 fc56_rows fc56_g23
  | 24, _ => orth_of_rowOK fc56 24 52 fc56_rows fc56_g24
  | 25, _ => orth_of_rowOK fc56 25 52 fc56_rows fc56_g25
  | 26, _ => orth_of_rowOK fc56 26 52 fc56_rows fc56_g26
  | 27, _ => orth_of_rowOK fc56 27 52 fc56_rows fc56_g27
  | 28, _ => orth_of_rowOK fc56 28 52 fc56_rows fc56_g28
  | 29, _ => orth_of_rowOK fc56 29 52 fc56_rows fc56_g29
  | 30, _ => orth_of_rowOK fc56 30 52 fc56_rows fc56_g30
  | 31, _ => orth_of_rowOK fc56 31 52 fc56_rows fc56_g31
  | 32, _ => orth_of_rowOK fc56 32 52 fc56_rows fc56_g32
  | 33, _ => orth_of_rowOK fc56 33 52 fc56_rows fc56_g33
  | 34, _ => orth_of_rowOK fc56 34 52 fc56_rows fc56_g34
  | 35, _ => orth_of_rowOK fc56 35 52 fc56_rows fc56_g35
  | 36, _ => orth_of_rowOK fc56 36 52 fc56_rows fc56_g36
  | 37, _ => orth_of_rowOK fc56 37 52 fc56_rows fc56_g37
  | 38, _ => orth_of_rowOK fc56 38 52 fc56_rows fc56_g38
  | 39, _ => orth_of_rowOK fc56 39 52 fc56_rows fc56_g39
  | 40, _ => orth_of_rowOK fc56 40 52 fc56_rows fc56_g40
  | 41, _ => orth_of_rowOK fc56 41 52 fc56_rows fc56_g41
  | 42, _ => orth_of_rowOK fc56 42 52 fc56_rows fc56_g42
  | 43, _ => orth_of_rowOK fc56 43 52 fc56_rows fc56_g43
  | 44, _ => orth_of_rowOK fc56 44 52 fc56_rows fc56_g44
  | 45, _ => orth_of_rowOK fc56 45 52 fc56_rows fc56_g45
  | 46, _ => orth_of_rowOK fc56 46 52 fc56_rows fc56_g46
  | 47, _ => orth_of_rowOK fc56 47 52 fc56_rows fc56_g47
  | 48, _ => orth_of_rowOK fc56 48 52 fc56_rows fc56_g48
  | 49, _ => orth_of_rowOK fc56 49 52 fc56_rows fc56_g49
  | 50, _ => orth_of_rowOK fc56 50 52 fc56_rows fc56_g50
  | 51, _ => orth_of_rowOK fc56 51 52 fc56_rows fc56_g51
  | i + 52, h => absurd h (by omega)
theorem olh_56_52 : IsOLH 56 52 fc56 := ⟨fc56_len, fc56_rows, fc56_cols, fc56_orth⟩

end OLH
