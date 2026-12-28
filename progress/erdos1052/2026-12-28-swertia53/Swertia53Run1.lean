import Swertia53Run0

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 6200

theorem swx_test_H51 : swxCheck false swxH51 = true := by
  decide +kernel

#print axioms swx_test_H51

end FiveSeedForest
