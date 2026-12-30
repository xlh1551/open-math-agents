import Wisteria53Row10

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 20000

theorem wst_r05 : wcrTest ([7, 17, 43, 127, 1087, 3391, 8191], 19620650315250173, 18014398509481984) = true := by
  decide +kernel

#print axioms wst_r05

end FiveSeedForest
