import Rule65536_reg
/-!
# The rule for `k = 4`: 65536 runs, 65534 columns

The design itself (65536 × 65534 integers) is never written out: only the field data is computed
(`Rule65536_reg.lean`), and `rule_general` does the rest.
-/
namespace OLH

/-- An orthogonal Latin hypercube with 65536 runs and 65534 columns exists (by the rule). -/
theorem exists_olh_rule_65536 : ∃ rows : List (List Int), IsOLH 65536 65534 rows :=
  rule_general 4 (by decide) (regData 4 (by decide) _ _ _ register_65536)

/-- With 65536 runs the largest number of columns of an orthogonal Latin hypercube is 65534. -/
theorem kstar_65536 : (∃ D : List (List Int), IsOLH 65536 65534 D)
    ∧ ¬ ∃ D : List (List Int), IsOLH 65536 65535 D :=
  ⟨exists_olh_rule_65536,
   fun ⟨D, hD⟩ => no_saturated_of_four_dvd 65536 (by decide) (by decide) D hD⟩

end OLH
