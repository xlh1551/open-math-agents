import Wisteria53Row17

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 20000

theorem wst_r14 : wcrTest ([7, 31, 37, 43, 67, 127, 211], 619856118553, 549755813888) = true := by
  decide +kernel

#print axioms wst_r14

end FiveSeedForest
