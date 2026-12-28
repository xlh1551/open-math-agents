import Thymus53Table3

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 20000

theorem tmx_test_A : tmxCheck true tmxA = true := by
  decide +kernel

theorem tmx_test_D : tmxCheck true tmxD = true := by
  decide +kernel

#print axioms tmx_test_A
#print axioms tmx_test_D

end FiveSeedForest
