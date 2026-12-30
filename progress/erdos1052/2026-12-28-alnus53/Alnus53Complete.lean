import Alnus53Q44C3

namespace FiveSeedForest

set_option maxHeartbeats 480000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 20000

theorem aln44cert : aliCertified aln44Base aln44Table 44 :=
  ali_certified aln44base aln44q0 aln44q1 aln44q2 aln44q3

#print axioms aln44cert

theorem alnComplete : aliCertified aln35Base aln35Table 35 ∧ aliCertified aln44Base aln44Table 44 :=
  ⟨aln35cert, aln44cert⟩

#print axioms alnComplete

end FiveSeedForest
