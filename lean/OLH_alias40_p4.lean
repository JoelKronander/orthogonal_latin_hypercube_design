import OLH_alias40

/-! Column checks for the design with 40 runs, part 5 of 10.  See `OLH_alias40.lean`. -/

namespace OLH

theorem alias_40_r16 : aliasRow40 40 21320 560 t40 t40_16 = true := by decide +kernel
theorem alias_40_r17 : aliasRow40 40 21320 560 t40 t40_17 = true := by decide +kernel
theorem alias_40_r18 : aliasRow40 40 21320 560 t40 t40_18 = true := by decide +kernel
theorem alias_40_r19 : aliasRow40 40 21320 560 t40 t40_19 = true := by decide +kernel

end OLH
