import OLH_alias40

/-! Column checks for the design with 40 runs, part 1 of 10.  See `OLH_alias40.lean`. -/

namespace OLH

theorem alias_40_r0 : aliasRow40 40 21320 560 t40 t40_0 = true := by decide +kernel
theorem alias_40_r1 : aliasRow40 40 21320 560 t40 t40_1 = true := by decide +kernel
theorem alias_40_r2 : aliasRow40 40 21320 560 t40 t40_2 = true := by decide +kernel
theorem alias_40_r3 : aliasRow40 40 21320 560 t40 t40_3 = true := by decide +kernel

end OLH
