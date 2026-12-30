import Wisteria53Row05

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 20000

theorem wst_r16 : wcrTest ([7, 37, 43, 607, 3391, 13567], 311005826625823, 281474976710656) = true := by
  decide +kernel

#print axioms wst_r16

end FiveSeedForest
