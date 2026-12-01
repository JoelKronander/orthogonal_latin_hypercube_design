import Designs.SecondOrder.Run40Base

/-! Column checks for the design with 40 runs, part 9 of 10.  See `Designs/SecondOrder/Run40Base.lean`. -/

namespace OLH

theorem alias_40_r32 : aliasRow40 40 21320 560 t40 t40_32 = true := by decide +kernel
theorem alias_40_r33 : aliasRow40 40 21320 560 t40 t40_33 = true := by decide +kernel
theorem alias_40_r34 : aliasRow40 40 21320 560 t40 t40_34 = true := by decide +kernel
theorem alias_40_r35 : aliasRow40 40 21320 560 t40 t40_35 = true := by decide +kernel

end OLH
