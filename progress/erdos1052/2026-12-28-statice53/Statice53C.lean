import Statice53B

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 6200

theorem stx_bin_2 :
    stxPart [false,true,true,false,true,true,true,false,true,true,true,true,true,true,true,true,true,true] = true ∧
    stxPart [false,false,true,false,true,true,false,true,true,true,true,true,true,true,true,true,true,true] = true := by
  decide +kernel

#print axioms stx_bin_2

end FiveSeedForest
