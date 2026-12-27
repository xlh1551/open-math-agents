import Juniper41Complete

namespace FiveSeedForest

set_option maxHeartbeats 300000000
set_option maxRecDepth 16000

theorem kyr_00 : jnpBatch 0 0 0 = true := by decide +kernel

theorem kyr_01 : jnpBatch 0 1 1 = true := by decide +kernel

theorem kyr_02 : jnpBatch 0 2 2 = true := by decide +kernel

theorem kyr_03 : jnpBatch 0 3 3 = true := by decide +kernel

theorem kyr_04 : jnpBatch 0 4 4 = true := by decide +kernel

theorem kyr_05 : jnpBatch 0 5 6 = true := by decide +kernel

#print axioms kyr_00
#print axioms kyr_01
#print axioms kyr_02
#print axioms kyr_03
#print axioms kyr_04
#print axioms kyr_05

end FiveSeedForest
