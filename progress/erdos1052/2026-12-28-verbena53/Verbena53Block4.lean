import Verbena53Block3

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 20000

theorem vrb_block4 :
    vrbScan false {53} vacRows 159000000 1000003 (∅) = true := by
  decide +kernel

#print axioms vrb_block4

end FiveSeedForest
