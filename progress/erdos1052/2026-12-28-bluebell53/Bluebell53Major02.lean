import Bluebell53Major01

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 480000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 20000

theorem blbMajor02 : blbMajor 2 = true := by
  decide +kernel

#print axioms blbMajor02

end FiveSeedForest
