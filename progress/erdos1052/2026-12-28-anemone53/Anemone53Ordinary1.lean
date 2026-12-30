import Anemone53Major0

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 480000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 20000

theorem aemOrdinary1 : aemOrdinary true = true := by
  decide +kernel

#print axioms aemOrdinary1

end FiveSeedForest
