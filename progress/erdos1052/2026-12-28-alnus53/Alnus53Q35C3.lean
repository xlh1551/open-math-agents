import Alnus53Q35C2

namespace FiveSeedForest

set_option maxHeartbeats 480000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 20000

theorem aln35q3 : oxsGen (aliQuarter aln35Table 1152 1536) 0 (2^35) 36 1 (oxsPrimes aln35Base) = true := by
  decide +kernel

#print axioms aln35q3

end FiveSeedForest
