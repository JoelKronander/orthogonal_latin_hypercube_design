import R16_d

/-! Columns 0–6 of the 16-run design. -/

namespace OLH

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem rule16_c0 : (col rule16 0).Perm (levels 16) := by decide +kernel
theorem rule16_g0 : rowOK (gramRow rule16 0 14) 0 14 = true := by decide +kernel
theorem rule16_c1 : (col rule16 1).Perm (levels 16) := by decide +kernel
theorem rule16_g1 : rowOK (gramRow rule16 1 14) 1 14 = true := by decide +kernel
theorem rule16_c2 : (col rule16 2).Perm (levels 16) := by decide +kernel
theorem rule16_g2 : rowOK (gramRow rule16 2 14) 2 14 = true := by decide +kernel
theorem rule16_c3 : (col rule16 3).Perm (levels 16) := by decide +kernel
theorem rule16_g3 : rowOK (gramRow rule16 3 14) 3 14 = true := by decide +kernel
theorem rule16_c4 : (col rule16 4).Perm (levels 16) := by decide +kernel
theorem rule16_g4 : rowOK (gramRow rule16 4 14) 4 14 = true := by decide +kernel
theorem rule16_c5 : (col rule16 5).Perm (levels 16) := by decide +kernel
theorem rule16_g5 : rowOK (gramRow rule16 5 14) 5 14 = true := by decide +kernel
theorem rule16_c6 : (col rule16 6).Perm (levels 16) := by decide +kernel
theorem rule16_g6 : rowOK (gramRow rule16 6 14) 6 14 = true := by decide +kernel

end OLH
