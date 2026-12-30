import Wisteria53Row07

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 20000

theorem wst_r13 : wcrTest ([31, 127, 157, 271, 1087, 2311, 3391, 13567], 19358667583299417327931, 18889465931478580854784) = true := by
  decide +kernel

#print axioms wst_r13

end FiveSeedForest
