import Trifolium53APart01

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 20000

theorem trfA_bin_02 :
    trfAPart [true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true] = true ∧
    trfAPart [false,false,false,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true] = true ∧
    trfAPart [true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true] = true ∧
    trfAPart [false,true,true,true,true,true,true,true] = true ∧
    trfAPart [false,true,true,true,false,true,true,true,true,true,true,true,true,true] = true ∧
    trfAPart [false,true,false,true,true,true,true,true,true,true,true] = true ∧
    trfAPart [false,true,true,true,true,false,true,true,true,true,true,true,true,true] = true ∧
    trfAPart [false,true,false,true,true,true,true,true,true,true,true,true] = true ∧
    trfAPart [false,true,true,false,true,true,true,true,true,true,true,true] = true := by
  decide +kernel

#print axioms trfA_bin_02

end FiveSeedForest
