import HawthornB

namespace FiveSeedForest

set_option maxHeartbeats 300000000
set_option maxRecDepth 16000

theorem haw_12 : gypBatch 2 2 4 = true := by decide +kernel

theorem haw_13 : gypBatch 2 5 11 = true := by decide +kernel

theorem haw_14 : gypBatch 2 12 20 = true := by decide +kernel

theorem haw_15 : gypBatch 3 0 1 = true := by decide +kernel

theorem haw_16 : gypBatch 3 2 4 = true := by decide +kernel

theorem haw_17 : gypBatch 3 5 19 = true := by decide +kernel

#print axioms haw_12
#print axioms haw_13
#print axioms haw_14
#print axioms haw_15
#print axioms haw_16
#print axioms haw_17

end FiveSeedForest
