import Swertia53Table1

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 6200

theorem swx_test_L39 : swxCheck true swxL39 = true := by
  decide +kernel

theorem swx_test_H20 : swxCheck false swxH20 = true := by
  decide +kernel

theorem swx_test_H24 : swxCheck false swxH24 = true := by
  decide +kernel

theorem swx_test_H37 : swxCheck false swxH37 = true := by
  decide +kernel

theorem swx_test_H49 : swxCheck false swxH49 = true := by
  decide +kernel

theorem swx_test_H66 : swxCheck false swxH66 = true := by
  decide +kernel

#print axioms swx_test_L39
#print axioms swx_test_H20
#print axioms swx_test_H24
#print axioms swx_test_H37
#print axioms swx_test_H49
#print axioms swx_test_H66

end FiveSeedForest
