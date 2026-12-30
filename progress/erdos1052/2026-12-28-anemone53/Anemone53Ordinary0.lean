import Anemone53Major4

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 480000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 20000

theorem aemOrdinary0 : aemOrdinary false = true := by
  decide +kernel

#print axioms aemOrdinary0

end FiveSeedForest
