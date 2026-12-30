import Anemone53Major1

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 480000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 20000

theorem aemMajor0 : aemMajor 0 = true := by
  decide +kernel

#print axioms aemMajor0

end FiveSeedForest
