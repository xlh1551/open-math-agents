import Bluebell53Minor14

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 480000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 20000

theorem blbMinor15 : blbMinor 15 = true := by
  decide +kernel

#print axioms blbMinor15

end FiveSeedForest
