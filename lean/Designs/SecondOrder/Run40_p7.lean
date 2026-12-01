import Designs.SecondOrder.Run40Base

/-! Column checks for the design with 40 runs, part 8 of 10.  See `Designs/SecondOrder/Run40Base.lean`. -/

namespace OLH

theorem alias_40_r28 : aliasRow40 40 21320 560 t40 t40_28 = true := by decide +kernel
theorem alias_40_r29 : aliasRow40 40 21320 560 t40 t40_29 = true := by decide +kernel
theorem alias_40_r30 : aliasRow40 40 21320 560 t40 t40_30 = true := by decide +kernel
theorem alias_40_r31 : aliasRow40 40 21320 560 t40 t40_31 = true := by decide +kernel

end OLH
