import Thymus53Run2

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 20000

theorem tmx_test_E : tmxCheck false tmxE = true := by
  decide +kernel

theorem tmx_test_F : tmxCheck false tmxF = true := by
  decide +kernel

theorem tmx_test_H : tmxCheck false tmxH = true := by
  decide +kernel

theorem tmx_test_I : tmxCheck false tmxI = true := by
  decide +kernel

theorem tmx_test_J : tmxCheck false tmxJ = true := by
  decide +kernel

#print axioms tmx_test_E
#print axioms tmx_test_F
#print axioms tmx_test_H
#print axioms tmx_test_I
#print axioms tmx_test_J

end FiveSeedForest
