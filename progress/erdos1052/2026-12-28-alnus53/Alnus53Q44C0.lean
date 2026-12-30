import Alnus53Data44

namespace FiveSeedForest

set_option maxHeartbeats 480000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 20000

theorem aln44q0 : oxsGen (aliQuarter aln44Table 0 384) 0 (2^44) 45 1 (oxsPrimes aln44Base) = true := by
  decide +kernel

#print axioms aln44q0

end FiveSeedForest
