import Designs.SecondOrder.Run40Base

/-! Column checks for the design with 40 runs, part 4 of 10.  See `Designs/SecondOrder/Run40Base.lean`. -/

namespace OLH

theorem alias_40_r12 : aliasRow40 40 21320 560 t40 t40_12 = true := by decide +kernel
theorem alias_40_r13 : aliasRow40 40 21320 560 t40 t40_13 = true := by decide +kernel
theorem alias_40_r14 : aliasRow40 40 21320 560 t40 t40_14 = true := by decide +kernel
theorem alias_40_r15 : aliasRow40 40 21320 560 t40 t40_15 = true := by decide +kernel

end OLH
