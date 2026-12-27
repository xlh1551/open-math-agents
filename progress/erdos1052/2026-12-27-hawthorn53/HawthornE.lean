import HawthornD

namespace FiveSeedForest

set_option maxHeartbeats 300000000
set_option maxRecDepth 16000

theorem haw_24 : gypBatch 6 5 16 = true := by decide +kernel

theorem haw_25 : gypBatch 7 0 6 = true := by decide +kernel

theorem haw_26 : gypBatch 7 7 15 = true := by decide +kernel

theorem haw_27 : gypBatch 8 0 14 = true := by decide +kernel

theorem haw_28 : gypBatch 9 0 13 = true := by decide +kernel

theorem haw_29 : gypBatch 10 0 12 = true := by decide +kernel

#print axioms haw_24
#print axioms haw_25
#print axioms haw_26
#print axioms haw_27
#print axioms haw_28
#print axioms haw_29

end FiveSeedForest
