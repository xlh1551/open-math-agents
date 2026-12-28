import Tanacetum53Table3

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 6200

theorem tcx_test_L00 : swxCheck true tcxL00 = true := by
  decide +kernel

theorem tcx_test_L14 : swxCheck true tcxL14 = true := by
  decide +kernel

theorem tcx_test_L26 : swxCheck true tcxL26 = true := by
  decide +kernel

theorem tcx_test_L27 : swxCheck true tcxL27 = true := by
  decide +kernel

#print axioms tcx_test_L00
#print axioms tcx_test_L14
#print axioms tcx_test_L26
#print axioms tcx_test_L27

end FiveSeedForest
