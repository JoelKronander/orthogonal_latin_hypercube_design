import R256_d

namespace OLH

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem rule256_g140 : rowOK (gramRow rule256 140 254) 140 254 = true := by decide +kernel

end OLH
