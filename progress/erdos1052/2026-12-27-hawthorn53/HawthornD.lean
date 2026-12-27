import HawthornC

namespace FiveSeedForest

set_option maxHeartbeats 300000000
set_option maxRecDepth 16000

theorem haw_18 : gypBatch 4 0 2 = true := by decide +kernel

theorem haw_19 : gypBatch 4 3 9 = true := by decide +kernel

theorem haw_20 : gypBatch 4 10 18 = true := by decide +kernel

theorem haw_21 : gypBatch 5 0 2 = true := by decide +kernel

theorem haw_22 : gypBatch 5 3 17 = true := by decide +kernel

theorem haw_23 : gypBatch 6 0 4 = true := by decide +kernel

#print axioms haw_18
#print axioms haw_19
#print axioms haw_20
#print axioms haw_21
#print axioms haw_22
#print axioms haw_23

end FiveSeedForest
