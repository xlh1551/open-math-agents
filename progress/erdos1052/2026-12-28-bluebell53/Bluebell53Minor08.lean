import Bluebell53Minor07

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 480000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 20000

theorem blbMinor08 : blbMinor 8 = true := by
  decide +kernel

#print axioms blbMinor08

end FiveSeedForest
