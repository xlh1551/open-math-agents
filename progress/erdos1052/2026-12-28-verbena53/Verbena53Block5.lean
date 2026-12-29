import Verbena53Block4

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 20000

theorem vrb_block5 :
    vrbScan false {53} vacRows (159000000*vac37.2.1) (1000003*vac37.2.2) (insert vac37.1 (∅)) = true := by
  decide +kernel

#print axioms vrb_block5

end FiveSeedForest
