import R256_d

namespace OLH

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem rule256_g41 : rowOK (gramRow rule256 41 254) 41 254 = true := by decide +kernel

end OLH
