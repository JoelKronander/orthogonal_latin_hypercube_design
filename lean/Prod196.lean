import Prod196a

/-! Product design with 196 runs, part 2: orthogonality. -/

namespace OLH

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem p196_orth : ∀ i, i < 16 → ∀ j, j < 16 → i ≠ j → dot (col p196 i) (col p196 j) = 0 := by
  decide +kernel

theorem olh_196_16 : IsOLH 196 16 p196 := ⟨p196_len, p196_rows, p196_cols, p196_orth⟩

end OLH
