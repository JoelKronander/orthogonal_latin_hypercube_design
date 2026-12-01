import Designs.SecondOrder.Run40Base

/-! Column checks for the design with 40 runs, part 3 of 10.  See `Designs/SecondOrder/Run40Base.lean`. -/

namespace OLH

theorem alias_40_r8 : aliasRow40 40 21320 560 t40 t40_8 = true := by decide +kernel
theorem alias_40_r9 : aliasRow40 40 21320 560 t40 t40_9 = true := by decide +kernel
theorem alias_40_r10 : aliasRow40 40 21320 560 t40 t40_10 = true := by decide +kernel
theorem alias_40_r11 : aliasRow40 40 21320 560 t40 t40_11 = true := by decide +kernel

end OLH
