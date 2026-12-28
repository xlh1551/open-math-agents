import Tanacetum53Run0

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 6200

theorem tcx_test_L48 : swxCheck true tcxL48 = true := by
  decide +kernel

theorem tcx_test_L49 : swxCheck true tcxL49 = true := by
  decide +kernel

theorem tcx_test_L50 : swxCheck true tcxL50 = true := by
  decide +kernel

theorem tcx_test_L51 : swxCheck true tcxL51 = true := by
  decide +kernel

theorem tcx_test_L52 : swxCheck true tcxL52 = true := by
  decide +kernel

#print axioms tcx_test_L48
#print axioms tcx_test_L49
#print axioms tcx_test_L50
#print axioms tcx_test_L51
#print axioms tcx_test_L52

end FiveSeedForest
