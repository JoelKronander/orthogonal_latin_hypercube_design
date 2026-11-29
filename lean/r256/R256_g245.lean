import R256_d

namespace OLH

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem rule256_g245 : rowOK (gramRow rule256 245 254) 245 254 = true := by decide +kernel

end OLH
