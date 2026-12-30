import Alnus53Q35C3

namespace FiveSeedForest

set_option maxHeartbeats 480000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 20000

theorem aln35cert : aliCertified aln35Base aln35Table 35 :=
  ali_certified aln35base aln35q0 aln35q1 aln35q2 aln35q3

#print axioms aln35cert

end FiveSeedForest
