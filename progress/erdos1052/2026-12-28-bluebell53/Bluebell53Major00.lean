import Bluebell53OrdinaryTest

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 480000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 20000

theorem blbMajor00 : blbMajor 0 = true := by
  decide +kernel

#print axioms blbMajor00

end FiveSeedForest
