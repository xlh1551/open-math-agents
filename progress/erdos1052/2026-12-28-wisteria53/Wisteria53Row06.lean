import Watercress53Complete

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 20000

theorem wst_r06 : wcrTest ([7, 17, 67, 127, 2311], 2340051581, 2147483648) = true := by
  decide +kernel

#print axioms wst_r06

end FiveSeedForest
