import Bluebell53Minor06

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 480000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 20000

theorem blbMinor07 : blbMinor 7 = true := by
  decide +kernel

#print axioms blbMinor07

end FiveSeedForest
