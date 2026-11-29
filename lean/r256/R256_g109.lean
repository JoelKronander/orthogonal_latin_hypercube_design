import R256_d

namespace OLH

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem rule256_g109 : rowOK (gramRow rule256 109 254) 109 254 = true := by decide +kernel

end OLH
