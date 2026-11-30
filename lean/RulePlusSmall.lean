import RulePlus
import Rule16
import Rule256
import Rule65536
/-!
# The rule with more factors, for the three registers that are checked in core Lean

`rule_plus` with the field data of `Rule16.lean`, `Rule256.lean` and `Rule65536.lean`.
-/
namespace OLH

/-- 32 runs, 28 columns. -/
theorem exists_olh_rule_32_28 : ∃ rows : List (List Int), IsOLH 32 28 rows :=
  rule_plus 2 1 (by decide) (regData 2 (by decide) _ _ _ register_16)

/-- 64 runs, 56 columns. -/
theorem exists_olh_rule_64_56 : ∃ rows : List (List Int), IsOLH 64 56 rows :=
  rule_plus 2 2 (by decide) (regData 2 (by decide) _ _ _ register_16)

/-- 128 runs, 112 columns. -/
theorem exists_olh_rule_128_112 : ∃ rows : List (List Int), IsOLH 128 112 rows :=
  rule_plus 2 3 (by decide) (regData 2 (by decide) _ _ _ register_16)

/-- 512 runs, 508 columns. -/
theorem exists_olh_rule_512_508 : ∃ rows : List (List Int), IsOLH 512 508 rows :=
  rule_plus 3 1 (by decide) (regData 3 (by decide) _ _ _ register_256)

/-- 1024 runs, 1016 columns. -/
theorem exists_olh_rule_1024_1016 : ∃ rows : List (List Int), IsOLH 1024 1016 rows :=
  rule_plus 3 2 (by decide) (regData 3 (by decide) _ _ _ register_256)

/-- 131072 runs, 131068 columns.  As for 65536 runs, the design is never written out. -/
theorem exists_olh_rule_131072 : ∃ rows : List (List Int), IsOLH 131072 131068 rows :=
  rule_plus 4 1 (by decide) (regData 4 (by decide) _ _ _ register_65536)

end OLH
