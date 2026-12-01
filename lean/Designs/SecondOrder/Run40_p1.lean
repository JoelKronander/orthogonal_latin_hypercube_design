import Designs.SecondOrder.Run40Base

/-! Column checks for the design with 40 runs, part 2 of 10.  See `Designs/SecondOrder/Run40Base.lean`. -/

namespace OLH

theorem alias_40_r4 : aliasRow40 40 21320 560 t40 t40_4 = true := by decide +kernel
theorem alias_40_r5 : aliasRow40 40 21320 560 t40 t40_5 = true := by decide +kernel
theorem alias_40_r6 : aliasRow40 40 21320 560 t40 t40_6 = true := by decide +kernel
theorem alias_40_r7 : aliasRow40 40 21320 560 t40 t40_7 = true := by decide +kernel

end OLH
