import Anemone53Other04

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 480000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 20000

theorem aemMinor1 : aemMinor 1 = true := by
  decide +kernel

#print axioms aemMinor1

end FiveSeedForest
