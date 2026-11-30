import R256_d

namespace OLH

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem rule256_g143 : rowOK (gramRow rule256 143 254) 143 254 = true := by decide +kernel

end OLH
