import Tilia53SPart05

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 20000

theorem tlxS_bin_06 :
    tlxSPart [false,false,true,true,true,false,true,false,true,true,true,true,true,true,true,true,true,true,true,true] = true := by
  decide +kernel

#print axioms tlxS_bin_06

end FiveSeedForest
