import HawthornA

namespace FiveSeedForest

set_option maxHeartbeats 300000000
set_option maxRecDepth 16000

theorem haw_06 : gypBatch 1 0 0 = true := by decide +kernel

theorem haw_07 : gypBatch 1 1 2 = true := by decide +kernel

theorem haw_08 : gypBatch 1 3 5 = true := by decide +kernel

theorem haw_09 : gypBatch 1 6 12 = true := by decide +kernel

theorem haw_10 : gypBatch 1 13 21 = true := by decide +kernel

theorem haw_11 : gypBatch 2 0 1 = true := by decide +kernel

#print axioms haw_06
#print axioms haw_07
#print axioms haw_08
#print axioms haw_09
#print axioms haw_10
#print axioms haw_11

end FiveSeedForest
