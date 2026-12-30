import Alnus53Q44C0

namespace FiveSeedForest

set_option maxHeartbeats 480000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 20000

theorem aln44q1 : oxsGen (aliQuarter aln44Table 384 768) 0 (2^44) 45 1 (oxsPrimes aln44Base) = true := by
  decide +kernel

#print axioms aln44q1

end FiveSeedForest
