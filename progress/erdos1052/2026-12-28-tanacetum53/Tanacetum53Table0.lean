import Tanacetum53Rows

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 6200

theorem tcx_ready_L00 : swxReady true tcxL00 := by
  unfold swxReady stxReady
  decide +kernel

theorem tcx_ready_L14 : swxReady true tcxL14 := by
  unfold swxReady stxReady
  decide +kernel

theorem tcx_ready_L26 : swxReady true tcxL26 := by
  unfold swxReady stxReady
  decide +kernel

theorem tcx_ready_L27 : swxReady true tcxL27 := by
  unfold swxReady stxReady
  decide +kernel

#print axioms tcx_ready_L00
#print axioms tcx_ready_L14
#print axioms tcx_ready_L26
#print axioms tcx_ready_L27

end FiveSeedForest
