import Anemone53Minor0

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 480000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 20000

theorem aemMinor2 : aemMinor 2 = true := by
  decide +kernel

#print axioms aemMinor2

end FiveSeedForest
