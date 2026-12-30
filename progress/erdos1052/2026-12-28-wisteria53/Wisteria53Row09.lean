import Wisteria53Row01

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 20000

theorem wst_r09 : wcrTest ([7, 37, 127, 271, 607, 1087, 3391], 19944300123802957, 18014398509481984) = true := by
  decide +kernel

#print axioms wst_r09

end FiveSeedForest
