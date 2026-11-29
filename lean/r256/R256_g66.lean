import R256_d

namespace OLH

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem rule256_g66 : rowOK (gramRow rule256 66 254) 66 254 = true := by decide +kernel

end OLH
