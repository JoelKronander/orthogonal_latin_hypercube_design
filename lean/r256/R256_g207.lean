import R256_d

namespace OLH

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem rule256_g207 : rowOK (gramRow rule256 207 254) 207 254 = true := by decide +kernel

end OLH
