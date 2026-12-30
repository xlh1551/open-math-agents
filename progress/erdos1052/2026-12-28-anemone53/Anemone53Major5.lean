import Anemone53Other02

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 480000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 20000

theorem aemMajor5 : aemMajor 5 = true := by
  decide +kernel

#print axioms aemMajor5

end FiveSeedForest
