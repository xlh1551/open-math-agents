import Silene53Part0

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 6200

theorem sli_bin_1 :
    sliPart [true,false,false,true,false,false,true,true,true,false,false,false,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true] = true ∧
    sliPart [false,true,false,false,false,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true] = true ∧
    sliPart [false,true,false,true,true,true,true,true,true,true,true,true,true,true,true] = true ∧
    sliPart [false,true,true,true,true,true,true,true,true,true,true] = true ∧
    sliPart [false,true,true] = true ∧
    sliPart [false,true,true,true] = true ∧
    sliPart [false,true,true,true,true] = true ∧
    sliPart [false,true,true,true,true,true] = true ∧
    sliPart [false,true,true,true,true,true,true] = true ∧
    sliPart [false,true,true,true,true,true,true,true] = true ∧
    sliPart [true,false,true,false,false,true,true,true,false,false,false,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true] = true ∧
    sliPart [true,true,false,false,true,true,true,false,false,false,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true] = true ∧
    sliPart [true,false,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true] = true ∧
    sliPart [true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true] = true ∧
    sliPart [true,true,true,true,true,true,true,true,true,true,true,true,true] = true := by
  decide +kernel

#print axioms sli_bin_1

end FiveSeedForest
