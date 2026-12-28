import Succisa53Part07

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 6200

theorem sccx_bin_08 :
    sccxPart [true,false,false,false,true,false,false,false,false,true,true,false,true,false,true,true,true,false,true,false,true,true,false,true,false,false,true,false,true,false,true,true,false,false,true,true,false,false,false] = true ∧
    sccxPart [true,false,false,false,true,false,false,false,true,true,true,false,true,false,true,true,true,false,true,false,true,true,false,true,false,false,true,false,true,false,true,true,false,false,true,true,false,false,false] = true ∧
    sccxPart [true,false,false,true,true,false,true,false,false,false,false,false,true,false,false,false,false,true,true,false,true,false,true,true,true,false,true,false,true,true,false,true,false,false,true,false,true,false,true,true,false,false,true,true,false,false,false] = true ∧
    sccxPart [true,true,false,false,false,false,false,true,false,false,false,false,true,true,false,true,false,true,true,true,false,true,false,true,true,false,true,false,false,true,false,true,false,true,true,false,false,true,true,false,false,false] = true ∧
    sccxPart [true,false,false,false,false,true,false,false,false,false,true,true,false,true,false,true,true,true,false,true,false,true,true,false,true,false,false,true,false,true,false,true,true,false,false,true,true,false,false,false] = true ∧
    sccxPart [true,false,false,true,false,false,false,false,true,true,false,true,false,true,true,true,false,true,false,true,true,false,true,false,false,true,false,true,false,true,true,false,false,true,true,false,false,false] = true ∧
    sccxPart [true,false,true,false,false,false,false,true,true,false,true,false,true,true,true,false,true,false,true,true,false,true,false,false,true,false,true,false,true,true,false,false,true,true,false,false,false] = true ∧
    sccxPart [true,true,false,false,false,false,true,true,false,true,false,true,true,true,false,true,false,true,true,false,true,false,false,true,false,true,false,true,true,false,false,true,true,false,false,false] = true ∧
    sccxPart [true,false,false,true,true,false,true,false,true,true,true,false,true,false,true,true,false,true,false,false,true,false,true,false,true,true,false,false,true,true,false,false,false] = true ∧
    sccxPart [true,false,true,true,false,true,false,true,true,true,false,true,false,true,true,false,true,false,false,true,false,true,false,true,true,false,false,true,true,false,false,false] = true ∧
    sccxPart [true,false,false,false,false,false,false,true,true,false,true,false,false,false,false,false,false,false,false,false,true,true,true,false,true,false,true,true,true,false,true,false,true,true,false,true,false,false,true,false,true,false,true,true,false,false,true,true,false,false,false] = true ∧
    sccxPart [true,false,false,false,false,true,true,false,true,false,false,false,false,false,false,false,false,false,true,true,true,false,true,false,true,true,true,false,true,false,true,true,false,true,false,false,true,false,true,false,true,true,false,false,true,true,false,false,false] = true ∧
    sccxPart [true,false,false,false,true,true,false,true,false,false,false,false,false,false,false,false,false,true,true,true,false,true,false,true,true,true,false,true,false,true,true,false,true,false,false,true,false,true,false,true,true,false,false,true,true,false,false,false] = true ∧
    sccxPart [true,false,true,true,false,true,false,false,false,false,false,false,false,false,false,true,true,true,false,true,false,true,true,true,false,true,false,true,true,false,true,false,false,true,false,true,false,true,true,false,false,true,true,false,false,false] = true ∧
    sccxPart [true,true,true,false,true,false,false,false,false,false,false,false,false,false,true,true,true,false,true,false,true,true,true,false,true,false,true,true,false,true,false,false,true,false,true,false,true,true,false,false,true,true,false,false,false] = true ∧
    sccxPart [true,true,false,false,false,false,false,false,false,false,false,true,true,true,false,true,false,true,true,true,false,true,false,true,true,false,true,false,false,true,false,true,false,true,true,false,false,true,true,false,false,false] = true ∧
    sccxPart [true,false,false,false,false,false,false,false,false,true,true,true,false,true,false,true,true,true,false,true,false,true,true,false,true,false,false,true,false,true,false,true,true,false,false,true,true,false,false,false] = true ∧
    sccxPart [true,false,false,false,false,false,false,true,true,true,false,true,false,true,true,true,false,true,false,true,true,false,true,false,false,true,false,true,false,true,true,false,false,true,true,false,false,false] = true ∧
    sccxPart [true,false,false,false,false,false,true,true,true,false,true,false,true,true,true,false,true,false,true,true,false,true,false,false,true,false,true,false,true,true,false,false,true,true,false,false,false] = true ∧
    sccxPart [true,false,false,false,false,true,true,true,false,true,false,true,true,true,false,true,false,true,true,false,true,false,false,true,false,true,false,true,true,false,false,true,true,false,false,false] = true := by
  decide +kernel

#print axioms sccx_bin_08

end FiveSeedForest
