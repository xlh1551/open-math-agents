import Ajuga53Search

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 10000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 20000

set_option maxHeartbeats 480000000 in
set_option maxRecDepth 64000 in
theorem aju_even : zzpRoot (ajuReserve 19 3 0) (19+1) (2^24) = true := by
  decide +kernel

#print axioms aju_even

end FiveSeedForest
