import Kerria41C

namespace FiveSeedForest

set_option maxHeartbeats 300000000
set_option maxRecDepth 16000

theorem kyr_18 : jnpBatch 2 5 11 = true := by decide +kernel

theorem kyr_19 : jnpBatch 3 0 1 = true := by decide +kernel

theorem kyr_20 : jnpBatch 3 2 2 = true := by decide +kernel

theorem kyr_21 : jnpBatch 3 3 5 = true := by decide +kernel

theorem kyr_22 : jnpBatch 3 6 10 = true := by decide +kernel

theorem kyr_23 : jnpBatch 4 0 2 = true := by decide +kernel

#print axioms kyr_18
#print axioms kyr_19
#print axioms kyr_20
#print axioms kyr_21
#print axioms kyr_22
#print axioms kyr_23

end FiveSeedForest
