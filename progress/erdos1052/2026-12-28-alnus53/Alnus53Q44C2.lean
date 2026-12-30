import Alnus53Q44C1

namespace FiveSeedForest

set_option maxHeartbeats 480000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 20000

theorem aln44q2 : oxsGen (aliQuarter aln44Table 768 1152) 0 (2^44) 45 1 (oxsPrimes aln44Base) = true := by
  decide +kernel

#print axioms aln44q2

end FiveSeedForest
