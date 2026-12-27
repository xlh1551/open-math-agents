import HawthornE

namespace FiveSeedForest

set_option maxHeartbeats 300000000
set_option maxRecDepth 16000

theorem haw_30 : gypBatch 11 0 11 = true := by decide +kernel

theorem haw_31 : gypBatch 12 0 10 = true := by decide +kernel

theorem haw_32 : gypBatch 13 0 9 = true := by decide +kernel

theorem haw_33 : gypBatch 14 0 8 = true := by decide +kernel

theorem haw_34 : gypBatch 15 0 7 = true := by decide +kernel

theorem haw_35 : gypBatch 16 0 6 = true := by decide +kernel

#print axioms haw_30
#print axioms haw_31
#print axioms haw_32
#print axioms haw_33
#print axioms haw_34
#print axioms haw_35

end FiveSeedForest
