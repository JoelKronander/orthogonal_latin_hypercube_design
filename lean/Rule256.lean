import RuleRegister
/-!
# The rule for `k = 3`: 256 runs, 254 columns

Register: `t^7 + t + 1`, `κ = 124`, `t^124 = t^6 + t^5 + t^4 + 1`.
-/
namespace OLH

theorem register_256 : RegisterOK 3 [true, true, false, false, false, false, false]
    [true, false, false, false, true, true, true] 124 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- An orthogonal Latin hypercube with 256 runs and 254 columns exists (by the rule). -/
theorem exists_olh_rule_256 : ∃ rows : List (List Int), IsOLH 256 254 rows :=
  rule_general 3 (by decide) (regData 3 (by decide) _ _ _ register_256)

/-- With 256 runs the largest number of columns of an orthogonal Latin hypercube is 254. -/
theorem kstar_rule_256 : (∃ D : List (List Int), IsOLH 256 254 D)
    ∧ ¬ ∃ D : List (List Int), IsOLH 256 255 D :=
  ⟨exists_olh_rule_256,
   fun ⟨D, hD⟩ => no_saturated_of_four_dvd 256 (by decide) (by decide) D hD⟩

end OLH
