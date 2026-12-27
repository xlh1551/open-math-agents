import Kerria41E

namespace FiveSeedForest

set_option maxHeartbeats 300000000
set_option maxRecDepth 16000

theorem kyr_30 : jnpBatch 10 0 3 = true := by decide +kernel

theorem kyr_31 : jnpBatch 11 0 2 = true := by decide +kernel

theorem kyr_32 : jnpBatch 12 0 1 = true := by decide +kernel

theorem kyr_33 : jnpBatch 13 0 0 = true := by decide +kernel

#print axioms kyr_30
#print axioms kyr_31
#print axioms kyr_32
#print axioms kyr_33

end FiveSeedForest
