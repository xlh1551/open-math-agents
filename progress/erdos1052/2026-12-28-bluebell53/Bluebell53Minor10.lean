import Bluebell53Minor09

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 480000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 20000

theorem blbMinor10 : blbMinor 10 = true := by
  decide +kernel

#print axioms blbMinor10

end FiveSeedForest
