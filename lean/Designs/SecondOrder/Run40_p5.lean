import Designs.SecondOrder.Run40Base

/-! Column checks for the design with 40 runs, part 6 of 10.  See `Designs/SecondOrder/Run40Base.lean`. -/

namespace OLH

theorem alias_40_r20 : aliasRow40 40 21320 560 t40 t40_20 = true := by decide +kernel
theorem alias_40_r21 : aliasRow40 40 21320 560 t40 t40_21 = true := by decide +kernel
theorem alias_40_r22 : aliasRow40 40 21320 560 t40 t40_22 = true := by decide +kernel
theorem alias_40_r23 : aliasRow40 40 21320 560 t40 t40_23 = true := by decide +kernel

end OLH
