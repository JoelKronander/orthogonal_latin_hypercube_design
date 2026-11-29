import FC60_p0
import FC60_p1
import FC60_p2
import FC60_p3
import FC60_p4
import FC60_p5

/-! The 60-run design with 52 columns is an orthogonal Latin hypercube. -/

namespace OLH

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem fc60_cols : ∀ j, j < 52 → (col fc60 j).Perm (levels 60)
  | 0, _ => fc60_c0
  | 1, _ => fc60_c1
  | 2, _ => fc60_c2
  | 3, _ => fc60_c3
  | 4, _ => fc60_c4
  | 5, _ => fc60_c5
  | 6, _ => fc60_c6
  | 7, _ => fc60_c7
  | 8, _ => fc60_c8
  | 9, _ => fc60_c9
  | 10, _ => fc60_c10
  | 11, _ => fc60_c11
  | 12, _ => fc60_c12
  | 13, _ => fc60_c13
  | 14, _ => fc60_c14
  | 15, _ => fc60_c15
  | 16, _ => fc60_c16
  | 17, _ => fc60_c17
  | 18, _ => fc60_c18
  | 19, _ => fc60_c19
  | 20, _ => fc60_c20
  | 21, _ => fc60_c21
  | 22, _ => fc60_c22
  | 23, _ => fc60_c23
  | 24, _ => fc60_c24
  | 25, _ => fc60_c25
  | 26, _ => fc60_c26
  | 27, _ => fc60_c27
  | 28, _ => fc60_c28
  | 29, _ => fc60_c29
  | 30, _ => fc60_c30
  | 31, _ => fc60_c31
  | 32, _ => fc60_c32
  | 33, _ => fc60_c33
  | 34, _ => fc60_c34
  | 35, _ => fc60_c35
  | 36, _ => fc60_c36
  | 37, _ => fc60_c37
  | 38, _ => fc60_c38
  | 39, _ => fc60_c39
  | 40, _ => fc60_c40
  | 41, _ => fc60_c41
  | 42, _ => fc60_c42
  | 43, _ => fc60_c43
  | 44, _ => fc60_c44
  | 45, _ => fc60_c45
  | 46, _ => fc60_c46
  | 47, _ => fc60_c47
  | 48, _ => fc60_c48
  | 49, _ => fc60_c49
  | 50, _ => fc60_c50
  | 51, _ => fc60_c51
  | j + 52, h => absurd h (by omega)
theorem fc60_orth : ∀ i, i < 52 → ∀ j, j < 52 → i ≠ j → dot (col fc60 i) (col fc60 j) = 0
  | 0, _ => orth_of_rowOK fc60 0 52 fc60_rows fc60_g0
  | 1, _ => orth_of_rowOK fc60 1 52 fc60_rows fc60_g1
  | 2, _ => orth_of_rowOK fc60 2 52 fc60_rows fc60_g2
  | 3, _ => orth_of_rowOK fc60 3 52 fc60_rows fc60_g3
  | 4, _ => orth_of_rowOK fc60 4 52 fc60_rows fc60_g4
  | 5, _ => orth_of_rowOK fc60 5 52 fc60_rows fc60_g5
  | 6, _ => orth_of_rowOK fc60 6 52 fc60_rows fc60_g6
  | 7, _ => orth_of_rowOK fc60 7 52 fc60_rows fc60_g7
  | 8, _ => orth_of_rowOK fc60 8 52 fc60_rows fc60_g8
  | 9, _ => orth_of_rowOK fc60 9 52 fc60_rows fc60_g9
  | 10, _ => orth_of_rowOK fc60 10 52 fc60_rows fc60_g10
  | 11, _ => orth_of_rowOK fc60 11 52 fc60_rows fc60_g11
  | 12, _ => orth_of_rowOK fc60 12 52 fc60_rows fc60_g12
  | 13, _ => orth_of_rowOK fc60 13 52 fc60_rows fc60_g13
  | 14, _ => orth_of_rowOK fc60 14 52 fc60_rows fc60_g14
  | 15, _ => orth_of_rowOK fc60 15 52 fc60_rows fc60_g15
  | 16, _ => orth_of_rowOK fc60 16 52 fc60_rows fc60_g16
  | 17, _ => orth_of_rowOK fc60 17 52 fc60_rows fc60_g17
  | 18, _ => orth_of_rowOK fc60 18 52 fc60_rows fc60_g18
  | 19, _ => orth_of_rowOK fc60 19 52 fc60_rows fc60_g19
  | 20, _ => orth_of_rowOK fc60 20 52 fc60_rows fc60_g20
  | 21, _ => orth_of_rowOK fc60 21 52 fc60_rows fc60_g21
  | 22, _ => orth_of_rowOK fc60 22 52 fc60_rows fc60_g22
  | 23, _ => orth_of_rowOK fc60 23 52 fc60_rows fc60_g23
  | 24, _ => orth_of_rowOK fc60 24 52 fc60_rows fc60_g24
  | 25, _ => orth_of_rowOK fc60 25 52 fc60_rows fc60_g25
  | 26, _ => orth_of_rowOK fc60 26 52 fc60_rows fc60_g26
  | 27, _ => orth_of_rowOK fc60 27 52 fc60_rows fc60_g27
  | 28, _ => orth_of_rowOK fc60 28 52 fc60_rows fc60_g28
  | 29, _ => orth_of_rowOK fc60 29 52 fc60_rows fc60_g29
  | 30, _ => orth_of_rowOK fc60 30 52 fc60_rows fc60_g30
  | 31, _ => orth_of_rowOK fc60 31 52 fc60_rows fc60_g31
  | 32, _ => orth_of_rowOK fc60 32 52 fc60_rows fc60_g32
  | 33, _ => orth_of_rowOK fc60 33 52 fc60_rows fc60_g33
  | 34, _ => orth_of_rowOK fc60 34 52 fc60_rows fc60_g34
  | 35, _ => orth_of_rowOK fc60 35 52 fc60_rows fc60_g35
  | 36, _ => orth_of_rowOK fc60 36 52 fc60_rows fc60_g36
  | 37, _ => orth_of_rowOK fc60 37 52 fc60_rows fc60_g37
  | 38, _ => orth_of_rowOK fc60 38 52 fc60_rows fc60_g38
  | 39, _ => orth_of_rowOK fc60 39 52 fc60_rows fc60_g39
  | 40, _ => orth_of_rowOK fc60 40 52 fc60_rows fc60_g40
  | 41, _ => orth_of_rowOK fc60 41 52 fc60_rows fc60_g41
  | 42, _ => orth_of_rowOK fc60 42 52 fc60_rows fc60_g42
  | 43, _ => orth_of_rowOK fc60 43 52 fc60_rows fc60_g43
  | 44, _ => orth_of_rowOK fc60 44 52 fc60_rows fc60_g44
  | 45, _ => orth_of_rowOK fc60 45 52 fc60_rows fc60_g45
  | 46, _ => orth_of_rowOK fc60 46 52 fc60_rows fc60_g46
  | 47, _ => orth_of_rowOK fc60 47 52 fc60_rows fc60_g47
  | 48, _ => orth_of_rowOK fc60 48 52 fc60_rows fc60_g48
  | 49, _ => orth_of_rowOK fc60 49 52 fc60_rows fc60_g49
  | 50, _ => orth_of_rowOK fc60 50 52 fc60_rows fc60_g50
  | 51, _ => orth_of_rowOK fc60 51 52 fc60_rows fc60_g51
  | i + 52, h => absurd h (by omega)
theorem olh_60_52 : IsOLH 60 52 fc60 := ⟨fc60_len, fc60_rows, fc60_cols, fc60_orth⟩

end OLH
