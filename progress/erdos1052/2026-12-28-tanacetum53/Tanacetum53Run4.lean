import Tanacetum53Run3

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 6200

theorem tcx_test_L43 : swxCheck true tcxL43 = true := by
  decide +kernel

theorem tcx_test_L46 : swxCheck true tcxL46 = true := by
  decide +kernel

theorem tcx_test_H48 : swxCheck false tcxH48 = true := by
  decide +kernel

theorem tcx_test_H61 : swxCheck false tcxH61 = true := by
  decide +kernel

#print axioms tcx_test_L43
#print axioms tcx_test_L46
#print axioms tcx_test_H48
#print axioms tcx_test_H61

end FiveSeedForest
