import Kerria41A

namespace FiveSeedForest

set_option maxHeartbeats 300000000
set_option maxRecDepth 16000

theorem kyr_06 : jnpBatch 0 7 13 = true := by decide +kernel

theorem kyr_07 : jnpBatch 1 0 0 = true := by decide +kernel

theorem kyr_08 : jnpBatch 1 1 1 = true := by decide +kernel

theorem kyr_09 : jnpBatch 1 2 2 = true := by decide +kernel

theorem kyr_10 : jnpBatch 1 3 3 = true := by decide +kernel

theorem kyr_11 : jnpBatch 1 4 4 = true := by decide +kernel

#print axioms kyr_06
#print axioms kyr_07
#print axioms kyr_08
#print axioms kyr_09
#print axioms kyr_10
#print axioms kyr_11

end FiveSeedForest
