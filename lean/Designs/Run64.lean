import Designs.Run64.Part0
import Designs.Run64.Part1
import Designs.Run64.Part10
import Designs.Run64.Part11
import Designs.Run64.Part2
import Designs.Run64.Part3
import Designs.Run64.Part4
import Designs.Run64.Part5
import Designs.Run64.Part6
import Designs.Run64.Part7
import Designs.Run64.Part8
import Designs.Run64.Part9

/-!
# The design with 64 runs and 60 columns (Section 4.2)

`olh_64_60`: it is an orthogonal Latin hypercube.  The columns are checked one by one in
`Designs/Run64/Part0.lean` to `Part11.lean`.
-/

namespace OLH

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem rule64_cols : ∀ j, j < 60 → (col rule64 j).Perm (levels 64)
  | 0, _ => rule64_c0
  | 1, _ => rule64_c1
  | 2, _ => rule64_c2
  | 3, _ => rule64_c3
  | 4, _ => rule64_c4
  | 5, _ => rule64_c5
  | 6, _ => rule64_c6
  | 7, _ => rule64_c7
  | 8, _ => rule64_c8
  | 9, _ => rule64_c9
  | 10, _ => rule64_c10
  | 11, _ => rule64_c11
  | 12, _ => rule64_c12
  | 13, _ => rule64_c13
  | 14, _ => rule64_c14
  | 15, _ => rule64_c15
  | 16, _ => rule64_c16
  | 17, _ => rule64_c17
  | 18, _ => rule64_c18
  | 19, _ => rule64_c19
  | 20, _ => rule64_c20
  | 21, _ => rule64_c21
  | 22, _ => rule64_c22
  | 23, _ => rule64_c23
  | 24, _ => rule64_c24
  | 25, _ => rule64_c25
  | 26, _ => rule64_c26
  | 27, _ => rule64_c27
  | 28, _ => rule64_c28
  | 29, _ => rule64_c29
  | 30, _ => rule64_c30
  | 31, _ => rule64_c31
  | 32, _ => rule64_c32
  | 33, _ => rule64_c33
  | 34, _ => rule64_c34
  | 35, _ => rule64_c35
  | 36, _ => rule64_c36
  | 37, _ => rule64_c37
  | 38, _ => rule64_c38
  | 39, _ => rule64_c39
  | 40, _ => rule64_c40
  | 41, _ => rule64_c41
  | 42, _ => rule64_c42
  | 43, _ => rule64_c43
  | 44, _ => rule64_c44
  | 45, _ => rule64_c45
  | 46, _ => rule64_c46
  | 47, _ => rule64_c47
  | 48, _ => rule64_c48
  | 49, _ => rule64_c49
  | 50, _ => rule64_c50
  | 51, _ => rule64_c51
  | 52, _ => rule64_c52
  | 53, _ => rule64_c53
  | 54, _ => rule64_c54
  | 55, _ => rule64_c55
  | 56, _ => rule64_c56
  | 57, _ => rule64_c57
  | 58, _ => rule64_c58
  | 59, _ => rule64_c59
  | j + 60, h => absurd h (by omega)
theorem rule64_orth : ∀ i, i < 60 → ∀ j, j < 60 → i ≠ j → dot (col rule64 i) (col rule64 j) = 0
  | 0, _ => orth_of_rowOK rule64 0 60 rule64_rows rule64_g0
  | 1, _ => orth_of_rowOK rule64 1 60 rule64_rows rule64_g1
  | 2, _ => orth_of_rowOK rule64 2 60 rule64_rows rule64_g2
  | 3, _ => orth_of_rowOK rule64 3 60 rule64_rows rule64_g3
  | 4, _ => orth_of_rowOK rule64 4 60 rule64_rows rule64_g4
  | 5, _ => orth_of_rowOK rule64 5 60 rule64_rows rule64_g5
  | 6, _ => orth_of_rowOK rule64 6 60 rule64_rows rule64_g6
  | 7, _ => orth_of_rowOK rule64 7 60 rule64_rows rule64_g7
  | 8, _ => orth_of_rowOK rule64 8 60 rule64_rows rule64_g8
  | 9, _ => orth_of_rowOK rule64 9 60 rule64_rows rule64_g9
  | 10, _ => orth_of_rowOK rule64 10 60 rule64_rows rule64_g10
  | 11, _ => orth_of_rowOK rule64 11 60 rule64_rows rule64_g11
  | 12, _ => orth_of_rowOK rule64 12 60 rule64_rows rule64_g12
  | 13, _ => orth_of_rowOK rule64 13 60 rule64_rows rule64_g13
  | 14, _ => orth_of_rowOK rule64 14 60 rule64_rows rule64_g14
  | 15, _ => orth_of_rowOK rule64 15 60 rule64_rows rule64_g15
  | 16, _ => orth_of_rowOK rule64 16 60 rule64_rows rule64_g16
  | 17, _ => orth_of_rowOK rule64 17 60 rule64_rows rule64_g17
  | 18, _ => orth_of_rowOK rule64 18 60 rule64_rows rule64_g18
  | 19, _ => orth_of_rowOK rule64 19 60 rule64_rows rule64_g19
  | 20, _ => orth_of_rowOK rule64 20 60 rule64_rows rule64_g20
  | 21, _ => orth_of_rowOK rule64 21 60 rule64_rows rule64_g21
  | 22, _ => orth_of_rowOK rule64 22 60 rule64_rows rule64_g22
  | 23, _ => orth_of_rowOK rule64 23 60 rule64_rows rule64_g23
  | 24, _ => orth_of_rowOK rule64 24 60 rule64_rows rule64_g24
  | 25, _ => orth_of_rowOK rule64 25 60 rule64_rows rule64_g25
  | 26, _ => orth_of_rowOK rule64 26 60 rule64_rows rule64_g26
  | 27, _ => orth_of_rowOK rule64 27 60 rule64_rows rule64_g27
  | 28, _ => orth_of_rowOK rule64 28 60 rule64_rows rule64_g28
  | 29, _ => orth_of_rowOK rule64 29 60 rule64_rows rule64_g29
  | 30, _ => orth_of_rowOK rule64 30 60 rule64_rows rule64_g30
  | 31, _ => orth_of_rowOK rule64 31 60 rule64_rows rule64_g31
  | 32, _ => orth_of_rowOK rule64 32 60 rule64_rows rule64_g32
  | 33, _ => orth_of_rowOK rule64 33 60 rule64_rows rule64_g33
  | 34, _ => orth_of_rowOK rule64 34 60 rule64_rows rule64_g34
  | 35, _ => orth_of_rowOK rule64 35 60 rule64_rows rule64_g35
  | 36, _ => orth_of_rowOK rule64 36 60 rule64_rows rule64_g36
  | 37, _ => orth_of_rowOK rule64 37 60 rule64_rows rule64_g37
  | 38, _ => orth_of_rowOK rule64 38 60 rule64_rows rule64_g38
  | 39, _ => orth_of_rowOK rule64 39 60 rule64_rows rule64_g39
  | 40, _ => orth_of_rowOK rule64 40 60 rule64_rows rule64_g40
  | 41, _ => orth_of_rowOK rule64 41 60 rule64_rows rule64_g41
  | 42, _ => orth_of_rowOK rule64 42 60 rule64_rows rule64_g42
  | 43, _ => orth_of_rowOK rule64 43 60 rule64_rows rule64_g43
  | 44, _ => orth_of_rowOK rule64 44 60 rule64_rows rule64_g44
  | 45, _ => orth_of_rowOK rule64 45 60 rule64_rows rule64_g45
  | 46, _ => orth_of_rowOK rule64 46 60 rule64_rows rule64_g46
  | 47, _ => orth_of_rowOK rule64 47 60 rule64_rows rule64_g47
  | 48, _ => orth_of_rowOK rule64 48 60 rule64_rows rule64_g48
  | 49, _ => orth_of_rowOK rule64 49 60 rule64_rows rule64_g49
  | 50, _ => orth_of_rowOK rule64 50 60 rule64_rows rule64_g50
  | 51, _ => orth_of_rowOK rule64 51 60 rule64_rows rule64_g51
  | 52, _ => orth_of_rowOK rule64 52 60 rule64_rows rule64_g52
  | 53, _ => orth_of_rowOK rule64 53 60 rule64_rows rule64_g53
  | 54, _ => orth_of_rowOK rule64 54 60 rule64_rows rule64_g54
  | 55, _ => orth_of_rowOK rule64 55 60 rule64_rows rule64_g55
  | 56, _ => orth_of_rowOK rule64 56 60 rule64_rows rule64_g56
  | 57, _ => orth_of_rowOK rule64 57 60 rule64_rows rule64_g57
  | 58, _ => orth_of_rowOK rule64 58 60 rule64_rows rule64_g58
  | 59, _ => orth_of_rowOK rule64 59 60 rule64_rows rule64_g59
  | i + 60, h => absurd h (by omega)
theorem olh_64_60 : IsOLH 64 60 rule64 := ⟨rule64_len, rule64_rows, rule64_cols, rule64_orth⟩

end OLH
