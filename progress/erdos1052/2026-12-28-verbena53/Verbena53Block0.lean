import Verbena53Data

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 20000

theorem vrb_block0 :
    vrbScan false {17} vacRows 120000 2353 (∅) = true := by
  decide +kernel

#print axioms vrb_block0

end FiveSeedForest
