import Tilia53SPart04

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 20000

theorem tlxS_bin_05 :
    tlxSPart [false,false,false,false,false,true,false,false,true,true,false,true,false,true,true,true,true,true,true,true,true,true,true,true,true] = true ∧
    tlxSPart [false,false,false,true,true,false,true,false,true,true,true,true,true,true,true,true,true,true,true,true] = true ∧
    tlxSPart [true,true,true,true,true,true,true,true,true,true,true,true,true] = true := by
  decide +kernel

#print axioms tlxS_bin_05

end FiveSeedForest
