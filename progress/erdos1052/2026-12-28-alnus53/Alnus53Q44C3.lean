import Alnus53Q44C2

namespace FiveSeedForest

set_option maxHeartbeats 480000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 20000

theorem aln44q3 : oxsGen (aliQuarter aln44Table 1152 1536) 0 (2^44) 45 1 (oxsPrimes aln44Base) = true := by
  decide +kernel

#print axioms aln44q3

end FiveSeedForest
