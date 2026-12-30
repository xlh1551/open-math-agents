import Alnus53Data35

namespace FiveSeedForest

set_option maxHeartbeats 480000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 20000

theorem aln35q0 : oxsGen (aliQuarter aln35Table 0 384) 0 (2^35) 36 1 (oxsPrimes aln35Base) = true := by
  decide +kernel

#print axioms aln35q0

end FiveSeedForest
