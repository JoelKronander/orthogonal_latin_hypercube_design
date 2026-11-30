import R256_d

namespace OLH

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem rule256_g53 : rowOK (gramRow rule256 53 254) 53 254 = true := by decide +kernel

end OLH
