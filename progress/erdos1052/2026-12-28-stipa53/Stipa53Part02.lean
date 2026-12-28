import Stipa53Part01

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 6200

theorem stpa_bin_02 :
    stpaPart [true,false,false,false,false,false,true,true,false,false,false,false,true,true,true,true,false,false,true,false,true,true,true,false,false,false,true,true,false,true,true,true,false,true,false,true,false,true,true] = true ∧
    stpaPart [false,true,true,false,false,false,true,false,true,true,false,false,true,false,true,true,true,false,false,false,true,true,false,true,true,true,false,true,false,true,false,true,true] = true ∧
    stpaPart [false,false,false,true,false,true,false,true,true,false,true,false,true,false,true,true,true,false,true,false,true,false,true,true] = true ∧
    stpaPart [true,true,false,false,false,false,false,true,true,true,false,false,false,true,false,true,true,false,false,true,false,true,true,true,false,false,false,true,true,false,true,true,true,false,true,false,true,false,true,true] = true ∧
    stpaPart [false,false,true,true] = true ∧
    stpaPart [true,false,false,false,false,true,false,false,false,true,false,false,false,false,false,true,true,true,false,false,false,true,false,true,true,false,false,true,false,true,true,true,false,false,false,true,true,false,true,true,true,false,true,false,true,false,true,true] = true ∧
    stpaPart [true,false,false,true,false,false,false,true,false,false,false,false,false,true,true,true,false,false,false,true,false,true,true,false,false,true,false,true,true,true,false,false,false,true,true,false,true,true,true,false,true,false,true,false,true,true] = true ∧
    stpaPart [true,false,true,false,false,false,true,false,false,false,false,false,true,true,true,false,false,false,true,false,true,true,false,false,true,false,true,true,true,false,false,false,true,true,false,true,true,true,false,true,false,true,false,true,true] = true ∧
    stpaPart [true,true,false,false,false,true,false,false,false,false,false,true,true,true,false,false,false,true,false,true,true,false,false,true,false,true,true,true,false,false,false,true,true,false,true,true,true,false,true,false,true,false,true,true] = true ∧
    stpaPart [true,false,false,true,false,false,false,false,false,true,true,true,false,false,false,true,false,true,true,false,false,true,false,true,true,true,false,false,false,true,true,false,true,true,true,false,true,false,true,false,true,true] = true ∧
    stpaPart [true,false,true,false,false,false,false,false,true,true,true,false,false,false,true,false,true,true,false,false,true,false,true,true,true,false,false,false,true,true,false,true,true,true,false,true,false,true,false,true,true] = true ∧
    stpaPart [true,false,false,false,true,true,true,false,false,false,true,false,true,true,false,false,true,false,true,true,true,false,false,false,true,true,false,true,true,true,false,true,false,true,false,true,true] = true ∧
    stpaPart [true,false,false,true,true,true,false,false,false,true,false,true,true,false,false,true,false,true,true,true,false,false,false,true,true,false,true,true,true,false,true,false,true,false,true,true] = true ∧
    stpaPart [true,false,true,true,true,false,false,false,true,false,true,true,false,false,true,false,true,true,true,false,false,false,true,true,false,true,true,true,false,true,false,true,false,true,true] = true ∧
    stpaPart [true,false,false,true,true,true,true,false,false,false,true,false,true,true,false,false,true,false,true,true,true,false,false,false,true,true,false,true,true,true,false,true,false,true,false,true,true] = true ∧
    stpaPart [true,false,true,true,true,true,false,false,false,true,false,true,true,false,false,true,false,true,true,true,false,false,false,true,true,false,true,true,true,false,true,false,true,false,true,true] = true ∧
    stpaPart [true,true,true,true,true,false,false,false,true,false,true,true,false,false,true,false,true,true,true,false,false,false,true,true,false,true,true,true,false,true,false,true,false,true,true] = true ∧
    stpaPart [true,false,false,false,true,true,true,true,false,false,true,false,true,true,false,false,true,false,true,true,true,false,false,false,true,true,false,true,true,true,false,true,false,true,false,true,true] = true ∧
    stpaPart [true,false,false,true,true,true,true,false,false,true,false,true,true,false,false,true,false,true,true,true,false,false,false,true,true,false,true,true,true,false,true,false,true,false,true,true] = true ∧
    stpaPart [true,false,true,true,true,true,false,false,true,false,true,true,false,false,true,false,true,true,true,false,false,false,true,true,false,true,true,true,false,true,false,true,false,true,true] = true := by
  decide +kernel

#print axioms stpa_bin_02

end FiveSeedForest
