import R16_d

/-! Columns 7–13 of the 16-run design. -/

namespace OLH

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem rule16_c7 : (col rule16 7).Perm (levels 16) := by decide +kernel
theorem rule16_g7 : rowOK (gramRow rule16 7 14) 7 14 = true := by decide +kernel
theorem rule16_c8 : (col rule16 8).Perm (levels 16) := by decide +kernel
theorem rule16_g8 : rowOK (gramRow rule16 8 14) 8 14 = true := by decide +kernel
theorem rule16_c9 : (col rule16 9).Perm (levels 16) := by decide +kernel
theorem rule16_g9 : rowOK (gramRow rule16 9 14) 9 14 = true := by decide +kernel
theorem rule16_c10 : (col rule16 10).Perm (levels 16) := by decide +kernel
theorem rule16_g10 : rowOK (gramRow rule16 10 14) 10 14 = true := by decide +kernel
theorem rule16_c11 : (col rule16 11).Perm (levels 16) := by decide +kernel
theorem rule16_g11 : rowOK (gramRow rule16 11 14) 11 14 = true := by decide +kernel
theorem rule16_c12 : (col rule16 12).Perm (levels 16) := by decide +kernel
theorem rule16_g12 : rowOK (gramRow rule16 12 14) 12 14 = true := by decide +kernel
theorem rule16_c13 : (col rule16 13).Perm (levels 16) := by decide +kernel
theorem rule16_g13 : rowOK (gramRow rule16 13 14) 13 14 = true := by decide +kernel

end OLH
