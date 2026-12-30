import Wisteria53Row09

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 20000

theorem wst_r12 : wcrTest ([17, 127, 271, 1087, 2311, 8191], 36116828207807829, 36028797018963968) = true := by
  decide +kernel

#print axioms wst_r12

end FiveSeedForest
