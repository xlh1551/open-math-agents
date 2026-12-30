import Anemone53Major3

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 480000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 20000

theorem aemOther05 : aemOther aemBucket 5 = true := by
  decide +kernel

#print axioms aemOther05

end FiveSeedForest
