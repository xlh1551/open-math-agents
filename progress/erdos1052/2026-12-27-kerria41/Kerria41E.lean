import Kerria41D

namespace FiveSeedForest

set_option maxHeartbeats 300000000
set_option maxRecDepth 16000

theorem kyr_24 : jnpBatch 4 3 9 = true := by decide +kernel

theorem kyr_25 : jnpBatch 5 0 8 = true := by decide +kernel

theorem kyr_26 : jnpBatch 6 0 7 = true := by decide +kernel

theorem kyr_27 : jnpBatch 7 0 6 = true := by decide +kernel

theorem kyr_28 : jnpBatch 8 0 5 = true := by decide +kernel

theorem kyr_29 : jnpBatch 9 0 4 = true := by decide +kernel

#print axioms kyr_24
#print axioms kyr_25
#print axioms kyr_26
#print axioms kyr_27
#print axioms kyr_28
#print axioms kyr_29

end FiveSeedForest
