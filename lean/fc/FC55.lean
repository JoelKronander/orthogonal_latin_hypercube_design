import FC55_p0
import FC55_p1
import FC55_p2
import FC55_p3
import FC55_p4

/-! The 55-run design with 48 columns is an orthogonal Latin hypercube. -/

namespace OLH

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem fc55_cols : ∀ j, j < 48 → (col fc55 j).Perm (levels 55)
  | 0, _ => fc55_c0
  | 1, _ => fc55_c1
  | 2, _ => fc55_c2
  | 3, _ => fc55_c3
  | 4, _ => fc55_c4
  | 5, _ => fc55_c5
  | 6, _ => fc55_c6
  | 7, _ => fc55_c7
  | 8, _ => fc55_c8
  | 9, _ => fc55_c9
  | 10, _ => fc55_c10
  | 11, _ => fc55_c11
  | 12, _ => fc55_c12
  | 13, _ => fc55_c13
  | 14, _ => fc55_c14
  | 15, _ => fc55_c15
  | 16, _ => fc55_c16
  | 17, _ => fc55_c17
  | 18, _ => fc55_c18
  | 19, _ => fc55_c19
  | 20, _ => fc55_c20
  | 21, _ => fc55_c21
  | 22, _ => fc55_c22
  | 23, _ => fc55_c23
  | 24, _ => fc55_c24
  | 25, _ => fc55_c25
  | 26, _ => fc55_c26
  | 27, _ => fc55_c27
  | 28, _ => fc55_c28
  | 29, _ => fc55_c29
  | 30, _ => fc55_c30
  | 31, _ => fc55_c31
  | 32, _ => fc55_c32
  | 33, _ => fc55_c33
  | 34, _ => fc55_c34
  | 35, _ => fc55_c35
  | 36, _ => fc55_c36
  | 37, _ => fc55_c37
  | 38, _ => fc55_c38
  | 39, _ => fc55_c39
  | 40, _ => fc55_c40
  | 41, _ => fc55_c41
  | 42, _ => fc55_c42
  | 43, _ => fc55_c43
  | 44, _ => fc55_c44
  | 45, _ => fc55_c45
  | 46, _ => fc55_c46
  | 47, _ => fc55_c47
  | j + 48, h => absurd h (by omega)
theorem fc55_orth : ∀ i, i < 48 → ∀ j, j < 48 → i ≠ j → dot (col fc55 i) (col fc55 j) = 0
  | 0, _ => orth_of_rowOK fc55 0 48 fc55_rows fc55_g0
  | 1, _ => orth_of_rowOK fc55 1 48 fc55_rows fc55_g1
  | 2, _ => orth_of_rowOK fc55 2 48 fc55_rows fc55_g2
  | 3, _ => orth_of_rowOK fc55 3 48 fc55_rows fc55_g3
  | 4, _ => orth_of_rowOK fc55 4 48 fc55_rows fc55_g4
  | 5, _ => orth_of_rowOK fc55 5 48 fc55_rows fc55_g5
  | 6, _ => orth_of_rowOK fc55 6 48 fc55_rows fc55_g6
  | 7, _ => orth_of_rowOK fc55 7 48 fc55_rows fc55_g7
  | 8, _ => orth_of_rowOK fc55 8 48 fc55_rows fc55_g8
  | 9, _ => orth_of_rowOK fc55 9 48 fc55_rows fc55_g9
  | 10, _ => orth_of_rowOK fc55 10 48 fc55_rows fc55_g10
  | 11, _ => orth_of_rowOK fc55 11 48 fc55_rows fc55_g11
  | 12, _ => orth_of_rowOK fc55 12 48 fc55_rows fc55_g12
  | 13, _ => orth_of_rowOK fc55 13 48 fc55_rows fc55_g13
  | 14, _ => orth_of_rowOK fc55 14 48 fc55_rows fc55_g14
  | 15, _ => orth_of_rowOK fc55 15 48 fc55_rows fc55_g15
  | 16, _ => orth_of_rowOK fc55 16 48 fc55_rows fc55_g16
  | 17, _ => orth_of_rowOK fc55 17 48 fc55_rows fc55_g17
  | 18, _ => orth_of_rowOK fc55 18 48 fc55_rows fc55_g18
  | 19, _ => orth_of_rowOK fc55 19 48 fc55_rows fc55_g19
  | 20, _ => orth_of_rowOK fc55 20 48 fc55_rows fc55_g20
  | 21, _ => orth_of_rowOK fc55 21 48 fc55_rows fc55_g21
  | 22, _ => orth_of_rowOK fc55 22 48 fc55_rows fc55_g22
  | 23, _ => orth_of_rowOK fc55 23 48 fc55_rows fc55_g23
  | 24, _ => orth_of_rowOK fc55 24 48 fc55_rows fc55_g24
  | 25, _ => orth_of_rowOK fc55 25 48 fc55_rows fc55_g25
  | 26, _ => orth_of_rowOK fc55 26 48 fc55_rows fc55_g26
  | 27, _ => orth_of_rowOK fc55 27 48 fc55_rows fc55_g27
  | 28, _ => orth_of_rowOK fc55 28 48 fc55_rows fc55_g28
  | 29, _ => orth_of_rowOK fc55 29 48 fc55_rows fc55_g29
  | 30, _ => orth_of_rowOK fc55 30 48 fc55_rows fc55_g30
  | 31, _ => orth_of_rowOK fc55 31 48 fc55_rows fc55_g31
  | 32, _ => orth_of_rowOK fc55 32 48 fc55_rows fc55_g32
  | 33, _ => orth_of_rowOK fc55 33 48 fc55_rows fc55_g33
  | 34, _ => orth_of_rowOK fc55 34 48 fc55_rows fc55_g34
  | 35, _ => orth_of_rowOK fc55 35 48 fc55_rows fc55_g35
  | 36, _ => orth_of_rowOK fc55 36 48 fc55_rows fc55_g36
  | 37, _ => orth_of_rowOK fc55 37 48 fc55_rows fc55_g37
  | 38, _ => orth_of_rowOK fc55 38 48 fc55_rows fc55_g38
  | 39, _ => orth_of_rowOK fc55 39 48 fc55_rows fc55_g39
  | 40, _ => orth_of_rowOK fc55 40 48 fc55_rows fc55_g40
  | 41, _ => orth_of_rowOK fc55 41 48 fc55_rows fc55_g41
  | 42, _ => orth_of_rowOK fc55 42 48 fc55_rows fc55_g42
  | 43, _ => orth_of_rowOK fc55 43 48 fc55_rows fc55_g43
  | 44, _ => orth_of_rowOK fc55 44 48 fc55_rows fc55_g44
  | 45, _ => orth_of_rowOK fc55 45 48 fc55_rows fc55_g45
  | 46, _ => orth_of_rowOK fc55 46 48 fc55_rows fc55_g46
  | 47, _ => orth_of_rowOK fc55 47 48 fc55_rows fc55_g47
  | i + 48, h => absurd h (by omega)
theorem olh_55_48 : IsOLH 55 48 fc55 := ⟨fc55_len, fc55_rows, fc55_cols, fc55_orth⟩

end OLH
