import Designs.SecondOrder.Run40Base

/-! Column checks for the design with 40 runs, part 7 of 10.  See `Designs/SecondOrder/Run40Base.lean`. -/

namespace OLH

theorem alias_40_r24 : aliasRow40 40 21320 560 t40 t40_24 = true := by decide +kernel
theorem alias_40_r25 : aliasRow40 40 21320 560 t40 t40_25 = true := by decide +kernel
theorem alias_40_r26 : aliasRow40 40 21320 560 t40 t40_26 = true := by decide +kernel
theorem alias_40_r27 : aliasRow40 40 21320 560 t40 t40_27 = true := by decide +kernel

end OLH
