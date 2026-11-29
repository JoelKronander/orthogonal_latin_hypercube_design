import R256_d

namespace OLH

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem rule256_g206 : rowOK (gramRow rule256 206 254) 206 254 = true := by decide +kernel

end OLH
