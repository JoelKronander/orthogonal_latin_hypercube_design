import FC61_p0
import FC61_p1
import FC61_p2
import FC61_p3
import FC61_p4
import FC61_p5

/-! The 61-run design with 52 columns is an orthogonal Latin hypercube. -/

namespace OLH

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem fc61_cols : ∀ j, j < 52 → (col fc61 j).Perm (levels 61)
  | 0, _ => fc61_c0
  | 1, _ => fc61_c1
  | 2, _ => fc61_c2
  | 3, _ => fc61_c3
  | 4, _ => fc61_c4
  | 5, _ => fc61_c5
  | 6, _ => fc61_c6
  | 7, _ => fc61_c7
  | 8, _ => fc61_c8
  | 9, _ => fc61_c9
  | 10, _ => fc61_c10
  | 11, _ => fc61_c11
  | 12, _ => fc61_c12
  | 13, _ => fc61_c13
  | 14, _ => fc61_c14
  | 15, _ => fc61_c15
  | 16, _ => fc61_c16
  | 17, _ => fc61_c17
  | 18, _ => fc61_c18
  | 19, _ => fc61_c19
  | 20, _ => fc61_c20
  | 21, _ => fc61_c21
  | 22, _ => fc61_c22
  | 23, _ => fc61_c23
  | 24, _ => fc61_c24
  | 25, _ => fc61_c25
  | 26, _ => fc61_c26
  | 27, _ => fc61_c27
  | 28, _ => fc61_c28
  | 29, _ => fc61_c29
  | 30, _ => fc61_c30
  | 31, _ => fc61_c31
  | 32, _ => fc61_c32
  | 33, _ => fc61_c33
  | 34, _ => fc61_c34
  | 35, _ => fc61_c35
  | 36, _ => fc61_c36
  | 37, _ => fc61_c37
  | 38, _ => fc61_c38
  | 39, _ => fc61_c39
  | 40, _ => fc61_c40
  | 41, _ => fc61_c41
  | 42, _ => fc61_c42
  | 43, _ => fc61_c43
  | 44, _ => fc61_c44
  | 45, _ => fc61_c45
  | 46, _ => fc61_c46
  | 47, _ => fc61_c47
  | 48, _ => fc61_c48
  | 49, _ => fc61_c49
  | 50, _ => fc61_c50
  | 51, _ => fc61_c51
  | j + 52, h => absurd h (by omega)
theorem fc61_orth : ∀ i, i < 52 → ∀ j, j < 52 → i ≠ j → dot (col fc61 i) (col fc61 j) = 0
  | 0, _ => orth_of_rowOK fc61 0 52 fc61_rows fc61_g0
  | 1, _ => orth_of_rowOK fc61 1 52 fc61_rows fc61_g1
  | 2, _ => orth_of_rowOK fc61 2 52 fc61_rows fc61_g2
  | 3, _ => orth_of_rowOK fc61 3 52 fc61_rows fc61_g3
  | 4, _ => orth_of_rowOK fc61 4 52 fc61_rows fc61_g4
  | 5, _ => orth_of_rowOK fc61 5 52 fc61_rows fc61_g5
  | 6, _ => orth_of_rowOK fc61 6 52 fc61_rows fc61_g6
  | 7, _ => orth_of_rowOK fc61 7 52 fc61_rows fc61_g7
  | 8, _ => orth_of_rowOK fc61 8 52 fc61_rows fc61_g8
  | 9, _ => orth_of_rowOK fc61 9 52 fc61_rows fc61_g9
  | 10, _ => orth_of_rowOK fc61 10 52 fc61_rows fc61_g10
  | 11, _ => orth_of_rowOK fc61 11 52 fc61_rows fc61_g11
  | 12, _ => orth_of_rowOK fc61 12 52 fc61_rows fc61_g12
  | 13, _ => orth_of_rowOK fc61 13 52 fc61_rows fc61_g13
  | 14, _ => orth_of_rowOK fc61 14 52 fc61_rows fc61_g14
  | 15, _ => orth_of_rowOK fc61 15 52 fc61_rows fc61_g15
  | 16, _ => orth_of_rowOK fc61 16 52 fc61_rows fc61_g16
  | 17, _ => orth_of_rowOK fc61 17 52 fc61_rows fc61_g17
  | 18, _ => orth_of_rowOK fc61 18 52 fc61_rows fc61_g18
  | 19, _ => orth_of_rowOK fc61 19 52 fc61_rows fc61_g19
  | 20, _ => orth_of_rowOK fc61 20 52 fc61_rows fc61_g20
  | 21, _ => orth_of_rowOK fc61 21 52 fc61_rows fc61_g21
  | 22, _ => orth_of_rowOK fc61 22 52 fc61_rows fc61_g22
  | 23, _ => orth_of_rowOK fc61 23 52 fc61_rows fc61_g23
  | 24, _ => orth_of_rowOK fc61 24 52 fc61_rows fc61_g24
  | 25, _ => orth_of_rowOK fc61 25 52 fc61_rows fc61_g25
  | 26, _ => orth_of_rowOK fc61 26 52 fc61_rows fc61_g26
  | 27, _ => orth_of_rowOK fc61 27 52 fc61_rows fc61_g27
  | 28, _ => orth_of_rowOK fc61 28 52 fc61_rows fc61_g28
  | 29, _ => orth_of_rowOK fc61 29 52 fc61_rows fc61_g29
  | 30, _ => orth_of_rowOK fc61 30 52 fc61_rows fc61_g30
  | 31, _ => orth_of_rowOK fc61 31 52 fc61_rows fc61_g31
  | 32, _ => orth_of_rowOK fc61 32 52 fc61_rows fc61_g32
  | 33, _ => orth_of_rowOK fc61 33 52 fc61_rows fc61_g33
  | 34, _ => orth_of_rowOK fc61 34 52 fc61_rows fc61_g34
  | 35, _ => orth_of_rowOK fc61 35 52 fc61_rows fc61_g35
  | 36, _ => orth_of_rowOK fc61 36 52 fc61_rows fc61_g36
  | 37, _ => orth_of_rowOK fc61 37 52 fc61_rows fc61_g37
  | 38, _ => orth_of_rowOK fc61 38 52 fc61_rows fc61_g38
  | 39, _ => orth_of_rowOK fc61 39 52 fc61_rows fc61_g39
  | 40, _ => orth_of_rowOK fc61 40 52 fc61_rows fc61_g40
  | 41, _ => orth_of_rowOK fc61 41 52 fc61_rows fc61_g41
  | 42, _ => orth_of_rowOK fc61 42 52 fc61_rows fc61_g42
  | 43, _ => orth_of_rowOK fc61 43 52 fc61_rows fc61_g43
  | 44, _ => orth_of_rowOK fc61 44 52 fc61_rows fc61_g44
  | 45, _ => orth_of_rowOK fc61 45 52 fc61_rows fc61_g45
  | 46, _ => orth_of_rowOK fc61 46 52 fc61_rows fc61_g46
  | 47, _ => orth_of_rowOK fc61 47 52 fc61_rows fc61_g47
  | 48, _ => orth_of_rowOK fc61 48 52 fc61_rows fc61_g48
  | 49, _ => orth_of_rowOK fc61 49 52 fc61_rows fc61_g49
  | 50, _ => orth_of_rowOK fc61 50 52 fc61_rows fc61_g50
  | 51, _ => orth_of_rowOK fc61 51 52 fc61_rows fc61_g51
  | i + 52, h => absurd h (by omega)
theorem olh_61_52 : IsOLH 61 52 fc61 := ⟨fc61_len, fc61_rows, fc61_cols, fc61_orth⟩

end OLH
