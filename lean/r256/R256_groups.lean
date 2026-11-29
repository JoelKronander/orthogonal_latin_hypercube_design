import OLH_groups
import R256_d

/-!
The 256 runs of the design `rule256` (Theorem 4) split into two classes of 128 runs, and every one of
the 254 columns sums to zero on both classes.  Core Lean 4 only; no `sorry`, no `native_decide`.
-/

namespace OLH

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The class of each run. -/
def lab256 : List Nat := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]

theorem lab256_lt : ∀ i, i < 256 → lab256.getD i 0 < 2 := by decide +kernel

theorem lab256_size : ∀ c, c < 2 → classSize lab256 256 c = ((128 : Nat) : Int) := by decide +kernel

theorem rule256_class0 : classVec rule256 lab256 256 254 0 = List.replicate 254 0 := by decide +kernel

theorem rule256_class1 : classVec rule256 lab256 256 254 1 = List.replicate 254 0 := by decide +kernel

theorem rule256_groups : GroupsOK rule256 lab256 256 254 2 128 := by
  refine ⟨lab256_lt, lab256_size, ?_⟩
  intro c hc
  have hc' : c = 0 ∨ c = 1 := by omega
  rcases hc' with rfl | rfl
  · exact rule256_class0
  · exact rule256_class1

end OLH

#print axioms OLH.rule256_groups
