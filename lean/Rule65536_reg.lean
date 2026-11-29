import RuleRegister
/-!
# The register for `k = 4`

Register: `t^15 + t + 1` (primitive), `κ = 32760`, `t^32760 = t^(-7) = t^14 + ... + t^8 + 1`.
The orbit check is one pass of `2^15 - 2 = 32766` steps on vectors of length 15.
-/
namespace OLH

theorem register_65536 : RegisterOK 4
    [true, true, false, false, false, false, false, false, false, false, false, false, false, false, false]
    [true, false, false, false, false, false, false, false, true, true, true, true, true, true, true]
    32760 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

end OLH
