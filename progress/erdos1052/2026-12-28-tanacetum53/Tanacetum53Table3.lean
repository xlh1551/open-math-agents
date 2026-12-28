import Tanacetum53Table2

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 6200

theorem tcx_ready_L43 : swxReady true tcxL43 := by
  unfold swxReady stxReady
  decide +kernel

theorem tcx_ready_L46 : swxReady true tcxL46 := by
  unfold swxReady stxReady
  decide +kernel

theorem tcx_ready_H48 : swxReady false tcxH48 := by
  unfold swxReady stxReady
  decide +kernel

theorem tcx_ready_H61 : swxReady false tcxH61 := by
  unfold swxReady stxReady
  decide +kernel

#print axioms tcx_ready_L43
#print axioms tcx_ready_L46
#print axioms tcx_ready_H48
#print axioms tcx_ready_H61

end FiveSeedForest
