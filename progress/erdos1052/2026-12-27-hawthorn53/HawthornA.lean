import GypsophilaComplete

namespace FiveSeedForest

set_option maxHeartbeats 300000000
set_option maxRecDepth 16000

theorem haw_00 : gypBatch 0 0 0 = true := by decide +kernel

theorem haw_01 : gypBatch 0 1 1 = true := by decide +kernel

theorem haw_02 : gypBatch 0 2 3 = true := by decide +kernel

theorem haw_03 : gypBatch 0 4 6 = true := by decide +kernel

theorem haw_04 : gypBatch 0 7 13 = true := by decide +kernel

theorem haw_05 : gypBatch 0 14 22 = true := by decide +kernel

#print axioms haw_00
#print axioms haw_01
#print axioms haw_02
#print axioms haw_03
#print axioms haw_04
#print axioms haw_05

end FiveSeedForest
