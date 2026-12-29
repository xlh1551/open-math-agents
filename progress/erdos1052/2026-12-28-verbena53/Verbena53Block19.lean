import Verbena53Block18

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 20000

theorem vrb_block19 :
    vrbScan true {17} vacRows (((120000*vrb13567.2.1)*vac31.2.1)*vac37.2.1) (((2353*vrb13567.2.2)*vac31.2.2)*vac37.2.2) (insert vac37.1 (insert vac31.1 (insert vrb13567.1 (∅)))) = true := by
  decide +kernel

#print axioms vrb_block19

end FiveSeedForest
