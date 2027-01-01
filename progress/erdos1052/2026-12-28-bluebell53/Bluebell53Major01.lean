import Bluebell53Major00

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 480000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 20000

theorem blbMajor01 : blbMajor 1 = true := by
  decide +kernel

#print axioms blbMajor01

end FiveSeedForest
