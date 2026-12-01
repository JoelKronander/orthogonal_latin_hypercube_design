import Designs.SecondOrder.Run40Base

/-! Column checks for the design with 40 runs, part 10 of 10.  See `Designs/SecondOrder/Run40Base.lean`. -/

namespace OLH

theorem alias_40_r36 : aliasRow40 40 21320 560 t40 t40_36 = true := by decide +kernel
theorem alias_40_r37 : aliasRow40 40 21320 560 t40 t40_37 = true := by decide +kernel

end OLH
