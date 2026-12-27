import Kerria41B

namespace FiveSeedForest

set_option maxHeartbeats 300000000
set_option maxRecDepth 16000

theorem kyr_12 : jnpBatch 1 5 5 = true := by decide +kernel

theorem kyr_13 : jnpBatch 1 6 12 = true := by decide +kernel

theorem kyr_14 : jnpBatch 2 0 0 = true := by decide +kernel

theorem kyr_15 : jnpBatch 2 1 1 = true := by decide +kernel

theorem kyr_16 : jnpBatch 2 2 2 = true := by decide +kernel

theorem kyr_17 : jnpBatch 2 3 4 = true := by decide +kernel

#print axioms kyr_12
#print axioms kyr_13
#print axioms kyr_14
#print axioms kyr_15
#print axioms kyr_16
#print axioms kyr_17

end FiveSeedForest
