import RuleRegister
/-!
# The rule for `k = 2`: 16 runs, 14 columns

Register: `t^3 + t + 1`, `κ = 6`, `t^6 = t^2 + 1`.
-/
namespace OLH

theorem register_16 : RegisterOK 2 [true, true, false] [true, false, true] 6 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- An orthogonal Latin hypercube with 16 runs and 14 columns exists (by the rule). -/
theorem exists_olh_rule_16 : ∃ rows : List (List Int), IsOLH 16 14 rows :=
  rule_general 2 (by decide) (regData 2 (by decide) _ _ _ register_16)

/-- With 16 runs the largest number of columns of an orthogonal Latin hypercube is 14. -/
theorem kstar_rule_16 : (∃ D : List (List Int), IsOLH 16 14 D)
    ∧ ¬ ∃ D : List (List Int), IsOLH 16 15 D :=
  ⟨exists_olh_rule_16,
   fun ⟨D, hD⟩ => no_saturated_of_four_dvd 16 (by decide) (by decide) D hD⟩

end OLH
