import Verbena53Block7

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 20000

theorem vrb_block8 :
    vrbScan false {17,53} vacRows 6360000000000 2353007059 (∅) = true := by
  decide +kernel

#print axioms vrb_block8

end FiveSeedForest
