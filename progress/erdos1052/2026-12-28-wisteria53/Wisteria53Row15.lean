import Wisteria53Row12

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 20000

theorem wst_r15 : wcrTest ([7, 67, 127, 157, 607, 3391], 19248314096767, 17592186044416) = true := by
  decide +kernel

#print axioms wst_r15

end FiveSeedForest
