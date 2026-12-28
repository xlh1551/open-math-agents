import Thymus53Run5

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 20000

theorem tmx_test_L : tmxCheck false tmxL = true := by
  decide +kernel

#print axioms tmx_test_L

end FiveSeedForest
