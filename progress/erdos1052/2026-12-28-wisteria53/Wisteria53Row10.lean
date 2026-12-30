import Wisteria53Row15

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 20000

theorem wst_r10 : wcrTest ([31, 37, 211, 271, 1087, 8191], 583958029057519, 562949953421312) = true := by
  decide +kernel

#print axioms wst_r10

end FiveSeedForest
