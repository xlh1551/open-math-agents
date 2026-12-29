import Verbena53Block9

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 20000

theorem vrb_block10 :
    vrbScan false {17,53} vacRows (6360000000000*vac31.2.1) (2353007059*vac31.2.2) (insert vac31.1 (∅)) = true := by
  decide +kernel

#print axioms vrb_block10

end FiveSeedForest
