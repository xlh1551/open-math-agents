import Stellaria53Part00

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 6200

theorem stlr_bin_01 :
    stlrPart [false,true,true,true,true,true,true,false,true,false,true,true,false,false,true,true,false,true,false,true,false,true] = true ∧
    stlrPart [true,false,false,false,true,true,false,true,false,false,true,true,true,true,true,true,true,true,true,false,true,false,true,true,false,false,true,true,false,true,false,true,false,true] = true ∧
    stlrPart [false,true,true,true,false,true,false,true,true,false,false,true,true,false,true,false,true,false,true] = true ∧
    stlrPart [true,false,false,false,false,false,false,false,true,true,false,true,false,false,true,true,true,true,true,true,true,true,true,false,true,false,true,true,false,false,true,true,false,true,false,true,false,true] = true ∧
    stlrPart [true,false,false,false,false,false,false,true,true,false,true,false,false,true,true,true,true,true,true,true,true,true,false,true,false,true,true,false,false,true,true,false,true,false,true,false,true] = true ∧
    stlrPart [true,false,false,true,false,false,false,false,true,true,false,true,false,false,true,true,true,true,true,true,true,true,true,false,true,false,true,true,false,false,true,true,false,true,false,true,false,true] = true ∧
    stlrPart [true,false,true,false,false,false,false,true,true,false,true,false,false,true,true,true,true,true,true,true,true,true,false,true,false,true,true,false,false,true,true,false,true,false,true,false,true] = true ∧
    stlrPart [true,false,false,true,true,false,true,false,false,true,true,true,true,true,true,true,true,true,false,true,false,true,true,false,false,true,true,false,true,false,true,false,true] = true ∧
    stlrPart [true,false,true,true,false,true,false,false,true,true,true,true,true,true,true,true,true,false,true,false,true,true,false,false,true,true,false,true,false,true,false,true] = true ∧
    stlrPart [true,true,false,false,true,true,true,true,true,true,true,true,true,false,true,false,true,true,false,false,true,true,false,true,false,true,false,true] = true ∧
    stlrPart [true,false,true,true,true,true,true,true,true,true,true,false,true,false,true,true,false,false,true,true,false,true,false,true,false,true] = true ∧
    stlrPart [true,true,false,true,true,false,false,true,true,false,true,false,true,false,true] = true ∧
    stlrPart [true,true,true,false,false,true,true,false,true,false,true,false,true] = true ∧
    stlrPart [true,false,true,true,false,true,false,true,false,true] = true ∧
    stlrPart [true,true,true,false,true,false,true,false,true] = true ∧
    stlrPart [true,true,false,true,false,true] = true ∧
    stlrPart [true,true,false,true] = true := by
  decide +kernel

#print axioms stlr_bin_01

end FiveSeedForest
