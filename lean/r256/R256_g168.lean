import R256_d

namespace OLH

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem rule256_g168 : rowOK (gramRow rule256 168 254) 168 254 = true := by decide +kernel

end OLH
