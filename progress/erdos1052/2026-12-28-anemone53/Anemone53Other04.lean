import Anemone53Ordinary0

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 480000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 20000

theorem aemOther04 : aemOther aemBucket 4 = true := by
  decide +kernel

#print axioms aemOther04

end FiveSeedForest
