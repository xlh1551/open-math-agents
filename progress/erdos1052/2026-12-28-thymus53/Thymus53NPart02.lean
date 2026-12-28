import Thymus53NPart01

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 20000

theorem tmxN_bin_02 :
    tmxNPart [true,true,false,true,false,true,false,true,true,true,true,false,true,true,true,false,true,true,true,true,false,true,false,true,true,true] = true ∧
    tmxNPart [true,false,false,true,true,true,true,false,true,true,true,false,true,true,true,true,false,true,false,true,true,true] = true ∧
    tmxNPart [true,false,false,false,false,false,true,false,true,false,false,false,true,false,false,true,false,true,false,true,false,true,true,true,true,false,true,true,true,false,true,true,true,true,false,true,false,true,true,true] = true ∧
    tmxNPart [false,true,false,true,false,true,true,true] = true ∧
    tmxNPart [false,true,false,true,true,true,true,false,true,false,true,true,true] = true ∧
    tmxNPart [false,false,true,true,true] = true ∧
    tmxNPart [true,true,true,true,false,true,true,true,true,false,true,false,true,true,true] = true ∧
    tmxNPart [true,true,true,true,true,false,true,true,true,false,true,true,true,true,false,true,false,true,true,true] = true ∧
    tmxNPart [true,true,false,true,false,true,true,true,true,false,true,true,true,false,true,true,true,true,false,true,false,true,true,true] = true ∧
    tmxNPart [true,true,false,false,true,false,true,false,true,false,true,true,true,true,false,true,true,true,false,true,true,true,true,false,true,false,true,true,true] = true ∧
    tmxNPart [true,false,true,false,false,true,false,true,false,true,false,true,true,true,true,false,true,true,true,false,true,true,true,true,false,true,false,true,true,true] = true ∧
    tmxNPart [true,true,false,false,false,true,false,false,true,false,true,false,true,false,true,true,true,true,false,true,true,true,false,true,true,true,true,false,true,false,true,true,true] = true ∧
    tmxNPart [true,true,false,true,false,false,false,true,false,false,true,false,true,false,true,false,true,true,true,true,false,true,true,true,false,true,true,true,true,false,true,false,true,true,true] = true ∧
    tmxNPart [true,false,true,false,true,false,false,false,true,false,false,true,false,true,false,true,false,true,true,true,true,false,true,true,true,false,true,true,true,true,false,true,false,true,true,true] = true ∧
    tmxNPart [true,false,false,true,false,true,false,false,false,true,false,false,true,false,true,false,true,false,true,true,true,true,false,true,true,true,false,true,true,true,true,false,true,false,true,true,true] = true ∧
    tmxNPart [true,false,false,false,false,true,false,true,false,false,false,true,false,false,true,false,true,false,true,false,true,true,true,true,false,true,true,true,false,true,true,true,true,false,true,false,true,true,true] = true ∧
    tmxNPart [true,false,false,false,false,false,false,true,false,true,false,false,false,true,false,false,true,false,true,false,true,false,true,true,true,true,false,true,true,true,false,true,true,true,true,false,true,false,true,true,true] = true ∧
    tmxNPart [true,true,false,false,false,true,true,true,true,false,true,true,true,false,true,true,true,true,false,true,false,true,true,true] = true := by
  decide +kernel

#print axioms tmxN_bin_02

end FiveSeedForest
