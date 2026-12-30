import Wisteria53Row03

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 20000

theorem wst_r04 : wcrTest ([31, 37, 53, 67, 607, 1087, 2311], 18631744737813609, 18014398509481984) = true := by
  decide +kernel

#print axioms wst_r04

end FiveSeedForest
