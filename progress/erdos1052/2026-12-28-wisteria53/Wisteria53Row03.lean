import Wisteria53Row16

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 20000

theorem wst_r03 : wcrTest ([7, 37, 43, 53, 607, 3391], 1214956055957, 1099511627776) = true := by
  decide +kernel

#print axioms wst_r03

end FiveSeedForest
