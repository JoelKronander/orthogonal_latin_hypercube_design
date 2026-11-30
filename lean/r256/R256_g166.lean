import R256_d

namespace OLH

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem rule256_g166 : rowOK (gramRow rule256 166 254) 166 254 = true := by decide +kernel

end OLH
