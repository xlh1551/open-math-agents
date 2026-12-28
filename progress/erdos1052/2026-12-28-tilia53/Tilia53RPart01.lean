import Tilia53RPart00

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 20000

theorem tlxR_bin_01 :
    tlxRPart [false,false,false,false,false,false,false,false,false,true,true,false,false,true,true,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true] = true ∧
    tlxRPart [true,false,true,true,false,false,true,true,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true] = true ∧
    tlxRPart [true,false,false,false,false,false,true,true,false,false,true,true,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true] = true ∧
    tlxRPart [true,true,true,false,false,true,true,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true] = true ∧
    tlxRPart [true,false,false,true,true,false,false,true,true,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true] = true ∧
    tlxRPart [true,true,false,false,false,false,false,false,true,true,false,false,true,true,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true] = true ∧
    tlxRPart [true,false,true,false,false,false,false,false,false,true,true,false,false,true,true,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true] = true ∧
    tlxRPart [true,false,false,true,false,false,false,false,false,false,true,true,false,false,true,true,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true] = true ∧
    tlxRPart [true,false,false,false,true,false,false,false,false,false,false,true,true,false,false,true,true,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true] = true ∧
    tlxRPart [true,false,false,false,false,false,false,false,true,true,false,false,true,true,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true] = true ∧
    tlxRPart [false,true,true,true,true,true,true,true,true] = true ∧
    tlxRPart [false,true,true,true,true,true,true,true] = true ∧
    tlxRPart [false,true,true,true,true,true,true] = true ∧
    tlxRPart [false,true,true,true,true,true] = true ∧
    tlxRPart [false,true,true,true,true] = true ∧
    tlxRPart [false,true,true,true] = true ∧
    tlxRPart [false,true,true] = true ∧
    tlxRPart [false,true] = true := by
  decide +kernel

#print axioms tlxR_bin_01

end FiveSeedForest
