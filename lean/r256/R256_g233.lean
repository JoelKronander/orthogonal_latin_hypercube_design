import R256_d

namespace OLH

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem rule256_g233 : rowOK (gramRow rule256 233 254) 233 254 = true := by decide +kernel

end OLH
