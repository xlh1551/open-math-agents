import Tanacetum53Run1

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 6200

theorem tcx_test_L24 : swxCheck true tcxL24 = true := by
  decide +kernel

theorem tcx_test_L47 : swxCheck true tcxL47 = true := by
  decide +kernel

theorem tcx_test_H45 : swxCheck false tcxH45 = true := by
  decide +kernel

#print axioms tcx_test_L24
#print axioms tcx_test_L47
#print axioms tcx_test_H45

end FiveSeedForest
