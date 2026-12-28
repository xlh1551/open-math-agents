import Tilia53RPart01

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 20000

theorem tlxR_bin_02 :
    tlxRPart [false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true] = true ∧
    tlxRPart [true,false,false,false,false,false,false,false,false,true,true,false,false,true,true,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true] = true ∧
    tlxRPart [false] = true := by
  decide +kernel

#print axioms tlxR_bin_02

end FiveSeedForest
