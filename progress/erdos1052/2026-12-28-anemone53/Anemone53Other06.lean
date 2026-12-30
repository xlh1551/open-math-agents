import Anemone53Ordinary1

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 480000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 20000

theorem aemOther06 : aemOther aemBucket 6 = true := by
  decide +kernel

#print axioms aemOther06

end FiveSeedForest
