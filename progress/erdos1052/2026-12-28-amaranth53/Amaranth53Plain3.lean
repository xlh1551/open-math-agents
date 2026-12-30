import Alnus53Complete

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 480000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 20000

theorem amrPlain3 : alyPlain aln35Base aln44Base aln35Table aln44Table 3 = true := by
  decide +kernel

#print axioms amrPlain3

end FiveSeedForest
