import Amaranth53Major0

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 480000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 20000

theorem amrMajor1 : alyMajor aln35Base aln44Base aln35Table aln44Table 1 = true := by
  decide +kernel

#print axioms amrMajor1

end FiveSeedForest
