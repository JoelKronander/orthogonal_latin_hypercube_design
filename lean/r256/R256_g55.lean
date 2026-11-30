import R256_d

namespace OLH

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem rule256_g55 : rowOK (gramRow rule256 55 254) 55 254 = true := by decide +kernel

end OLH
