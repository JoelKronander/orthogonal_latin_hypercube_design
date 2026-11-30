import FC57_p0
import FC57_p1
import FC57_p2
import FC57_p3
import FC57_p4
import FC57_p5

/-! The 57-run design with 52 columns is an orthogonal Latin hypercube. -/

namespace OLH

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem fc57_cols : ∀ j, j < 52 → (col fc57 j).Perm (levels 57)
  | 0, _ => fc57_c0
  | 1, _ => fc57_c1
  | 2, _ => fc57_c2
  | 3, _ => fc57_c3
  | 4, _ => fc57_c4
  | 5, _ => fc57_c5
  | 6, _ => fc57_c6
  | 7, _ => fc57_c7
  | 8, _ => fc57_c8
  | 9, _ => fc57_c9
  | 10, _ => fc57_c10
  | 11, _ => fc57_c11
  | 12, _ => fc57_c12
  | 13, _ => fc57_c13
  | 14, _ => fc57_c14
  | 15, _ => fc57_c15
  | 16, _ => fc57_c16
  | 17, _ => fc57_c17
  | 18, _ => fc57_c18
  | 19, _ => fc57_c19
  | 20, _ => fc57_c20
  | 21, _ => fc57_c21
  | 22, _ => fc57_c22
  | 23, _ => fc57_c23
  | 24, _ => fc57_c24
  | 25, _ => fc57_c25
  | 26, _ => fc57_c26
  | 27, _ => fc57_c27
  | 28, _ => fc57_c28
  | 29, _ => fc57_c29
  | 30, _ => fc57_c30
  | 31, _ => fc57_c31
  | 32, _ => fc57_c32
  | 33, _ => fc57_c33
  | 34, _ => fc57_c34
  | 35, _ => fc57_c35
  | 36, _ => fc57_c36
  | 37, _ => fc57_c37
  | 38, _ => fc57_c38
  | 39, _ => fc57_c39
  | 40, _ => fc57_c40
  | 41, _ => fc57_c41
  | 42, _ => fc57_c42
  | 43, _ => fc57_c43
  | 44, _ => fc57_c44
  | 45, _ => fc57_c45
  | 46, _ => fc57_c46
  | 47, _ => fc57_c47
  | 48, _ => fc57_c48
  | 49, _ => fc57_c49
  | 50, _ => fc57_c50
  | 51, _ => fc57_c51
  | j + 52, h => absurd h (by omega)
theorem fc57_orth : ∀ i, i < 52 → ∀ j, j < 52 → i ≠ j → dot (col fc57 i) (col fc57 j) = 0
  | 0, _ => orth_of_rowOK fc57 0 52 fc57_rows fc57_g0
  | 1, _ => orth_of_rowOK fc57 1 52 fc57_rows fc57_g1
  | 2, _ => orth_of_rowOK fc57 2 52 fc57_rows fc57_g2
  | 3, _ => orth_of_rowOK fc57 3 52 fc57_rows fc57_g3
  | 4, _ => orth_of_rowOK fc57 4 52 fc57_rows fc57_g4
  | 5, _ => orth_of_rowOK fc57 5 52 fc57_rows fc57_g5
  | 6, _ => orth_of_rowOK fc57 6 52 fc57_rows fc57_g6
  | 7, _ => orth_of_rowOK fc57 7 52 fc57_rows fc57_g7
  | 8, _ => orth_of_rowOK fc57 8 52 fc57_rows fc57_g8
  | 9, _ => orth_of_rowOK fc57 9 52 fc57_rows fc57_g9
  | 10, _ => orth_of_rowOK fc57 10 52 fc57_rows fc57_g10
  | 11, _ => orth_of_rowOK fc57 11 52 fc57_rows fc57_g11
  | 12, _ => orth_of_rowOK fc57 12 52 fc57_rows fc57_g12
  | 13, _ => orth_of_rowOK fc57 13 52 fc57_rows fc57_g13
  | 14, _ => orth_of_rowOK fc57 14 52 fc57_rows fc57_g14
  | 15, _ => orth_of_rowOK fc57 15 52 fc57_rows fc57_g15
  | 16, _ => orth_of_rowOK fc57 16 52 fc57_rows fc57_g16
  | 17, _ => orth_of_rowOK fc57 17 52 fc57_rows fc57_g17
  | 18, _ => orth_of_rowOK fc57 18 52 fc57_rows fc57_g18
  | 19, _ => orth_of_rowOK fc57 19 52 fc57_rows fc57_g19
  | 20, _ => orth_of_rowOK fc57 20 52 fc57_rows fc57_g20
  | 21, _ => orth_of_rowOK fc57 21 52 fc57_rows fc57_g21
  | 22, _ => orth_of_rowOK fc57 22 52 fc57_rows fc57_g22
  | 23, _ => orth_of_rowOK fc57 23 52 fc57_rows fc57_g23
  | 24, _ => orth_of_rowOK fc57 24 52 fc57_rows fc57_g24
  | 25, _ => orth_of_rowOK fc57 25 52 fc57_rows fc57_g25
  | 26, _ => orth_of_rowOK fc57 26 52 fc57_rows fc57_g26
  | 27, _ => orth_of_rowOK fc57 27 52 fc57_rows fc57_g27
  | 28, _ => orth_of_rowOK fc57 28 52 fc57_rows fc57_g28
  | 29, _ => orth_of_rowOK fc57 29 52 fc57_rows fc57_g29
  | 30, _ => orth_of_rowOK fc57 30 52 fc57_rows fc57_g30
  | 31, _ => orth_of_rowOK fc57 31 52 fc57_rows fc57_g31
  | 32, _ => orth_of_rowOK fc57 32 52 fc57_rows fc57_g32
  | 33, _ => orth_of_rowOK fc57 33 52 fc57_rows fc57_g33
  | 34, _ => orth_of_rowOK fc57 34 52 fc57_rows fc57_g34
  | 35, _ => orth_of_rowOK fc57 35 52 fc57_rows fc57_g35
  | 36, _ => orth_of_rowOK fc57 36 52 fc57_rows fc57_g36
  | 37, _ => orth_of_rowOK fc57 37 52 fc57_rows fc57_g37
  | 38, _ => orth_of_rowOK fc57 38 52 fc57_rows fc57_g38
  | 39, _ => orth_of_rowOK fc57 39 52 fc57_rows fc57_g39
  | 40, _ => orth_of_rowOK fc57 40 52 fc57_rows fc57_g40
  | 41, _ => orth_of_rowOK fc57 41 52 fc57_rows fc57_g41
  | 42, _ => orth_of_rowOK fc57 42 52 fc57_rows fc57_g42
  | 43, _ => orth_of_rowOK fc57 43 52 fc57_rows fc57_g43
  | 44, _ => orth_of_rowOK fc57 44 52 fc57_rows fc57_g44
  | 45, _ => orth_of_rowOK fc57 45 52 fc57_rows fc57_g45
  | 46, _ => orth_of_rowOK fc57 46 52 fc57_rows fc57_g46
  | 47, _ => orth_of_rowOK fc57 47 52 fc57_rows fc57_g47
  | 48, _ => orth_of_rowOK fc57 48 52 fc57_rows fc57_g48
  | 49, _ => orth_of_rowOK fc57 49 52 fc57_rows fc57_g49
  | 50, _ => orth_of_rowOK fc57 50 52 fc57_rows fc57_g50
  | 51, _ => orth_of_rowOK fc57 51 52 fc57_rows fc57_g51
  | i + 52, h => absurd h (by omega)
theorem olh_57_52 : IsOLH 57 52 fc57 := ⟨fc57_len, fc57_rows, fc57_cols, fc57_orth⟩

end OLH
