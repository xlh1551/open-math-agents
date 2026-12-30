import Anemone53Major2

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 480000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 20000

theorem aemMajor4 : aemMajor 4 = true := by
  decide +kernel

#print axioms aemMajor4

end FiveSeedForest
