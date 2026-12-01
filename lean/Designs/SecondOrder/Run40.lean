import Designs.SecondOrder.Run40_p0
import Designs.SecondOrder.Run40_p1
import Designs.SecondOrder.Run40_p2
import Designs.SecondOrder.Run40_p3
import Designs.SecondOrder.Run40_p4
import Designs.SecondOrder.Run40_p5
import Designs.SecondOrder.Run40_p6
import Designs.SecondOrder.Run40_p7
import Designs.SecondOrder.Run40_p8
import Designs.SecondOrder.Run40_p9

/-! The theorems `alias_40_le` and `alias_40_ge` for the design with 40 runs.  See `Designs/SecondOrder/Run40Base.lean`. -/

namespace OLH

/-- In the design with 40 runs, no column has a correlation above 0.560 in absolute value with a
square or a product of columns. -/
theorem alias_40_le : aliasLe40 40 21320 560 t40 = true :=
  allCons40 (aliasRow40 40 21320 560 t40) t40_0 _ alias_40_r0 <|
  allCons40 (aliasRow40 40 21320 560 t40) t40_1 _ alias_40_r1 <|
  allCons40 (aliasRow40 40 21320 560 t40) t40_2 _ alias_40_r2 <|
  allCons40 (aliasRow40 40 21320 560 t40) t40_3 _ alias_40_r3 <|
  allCons40 (aliasRow40 40 21320 560 t40) t40_4 _ alias_40_r4 <|
  allCons40 (aliasRow40 40 21320 560 t40) t40_5 _ alias_40_r5 <|
  allCons40 (aliasRow40 40 21320 560 t40) t40_6 _ alias_40_r6 <|
  allCons40 (aliasRow40 40 21320 560 t40) t40_7 _ alias_40_r7 <|
  allCons40 (aliasRow40 40 21320 560 t40) t40_8 _ alias_40_r8 <|
  allCons40 (aliasRow40 40 21320 560 t40) t40_9 _ alias_40_r9 <|
  allCons40 (aliasRow40 40 21320 560 t40) t40_10 _ alias_40_r10 <|
  allCons40 (aliasRow40 40 21320 560 t40) t40_11 _ alias_40_r11 <|
  allCons40 (aliasRow40 40 21320 560 t40) t40_12 _ alias_40_r12 <|
  allCons40 (aliasRow40 40 21320 560 t40) t40_13 _ alias_40_r13 <|
  allCons40 (aliasRow40 40 21320 560 t40) t40_14 _ alias_40_r14 <|
  allCons40 (aliasRow40 40 21320 560 t40) t40_15 _ alias_40_r15 <|
  allCons40 (aliasRow40 40 21320 560 t40) t40_16 _ alias_40_r16 <|
  allCons40 (aliasRow40 40 21320 560 t40) t40_17 _ alias_40_r17 <|
  allCons40 (aliasRow40 40 21320 560 t40) t40_18 _ alias_40_r18 <|
  allCons40 (aliasRow40 40 21320 560 t40) t40_19 _ alias_40_r19 <|
  allCons40 (aliasRow40 40 21320 560 t40) t40_20 _ alias_40_r20 <|
  allCons40 (aliasRow40 40 21320 560 t40) t40_21 _ alias_40_r21 <|
  allCons40 (aliasRow40 40 21320 560 t40) t40_22 _ alias_40_r22 <|
  allCons40 (aliasRow40 40 21320 560 t40) t40_23 _ alias_40_r23 <|
  allCons40 (aliasRow40 40 21320 560 t40) t40_24 _ alias_40_r24 <|
  allCons40 (aliasRow40 40 21320 560 t40) t40_25 _ alias_40_r25 <|
  allCons40 (aliasRow40 40 21320 560 t40) t40_26 _ alias_40_r26 <|
  allCons40 (aliasRow40 40 21320 560 t40) t40_27 _ alias_40_r27 <|
  allCons40 (aliasRow40 40 21320 560 t40) t40_28 _ alias_40_r28 <|
  allCons40 (aliasRow40 40 21320 560 t40) t40_29 _ alias_40_r29 <|
  allCons40 (aliasRow40 40 21320 560 t40) t40_30 _ alias_40_r30 <|
  allCons40 (aliasRow40 40 21320 560 t40) t40_31 _ alias_40_r31 <|
  allCons40 (aliasRow40 40 21320 560 t40) t40_32 _ alias_40_r32 <|
  allCons40 (aliasRow40 40 21320 560 t40) t40_33 _ alias_40_r33 <|
  allCons40 (aliasRow40 40 21320 560 t40) t40_34 _ alias_40_r34 <|
  allCons40 (aliasRow40 40 21320 560 t40) t40_35 _ alias_40_r35 <|
  allCons40 (aliasRow40 40 21320 560 t40) t40_36 _ alias_40_r36 <|
  allCons40 (aliasRow40 40 21320 560 t40) t40_37 _ alias_40_r37 <|
  rfl

/-- Column 23 and the product of columns 20 and 28 have a correlation of at least 0.559 in absolute value. -/
theorem alias_40_ge : aliasGe40 40 21320 559 t40_22 t40_19 t40_27 = true := by decide +kernel

end OLH
