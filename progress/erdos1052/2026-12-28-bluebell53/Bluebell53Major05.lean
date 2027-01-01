import Bluebell53Major04

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 480000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 20000

theorem blbMajor05 : blbMajor 5 = true := by
  decide +kernel

#print axioms blbMajor05

end FiveSeedForest
