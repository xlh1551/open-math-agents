import Tanacetum53Table0

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 6200

theorem tcx_ready_L48 : swxReady true tcxL48 := by
  unfold swxReady stxReady
  decide +kernel

theorem tcx_ready_L49 : swxReady true tcxL49 := by
  unfold swxReady stxReady
  decide +kernel

theorem tcx_ready_L50 : swxReady true tcxL50 := by
  unfold swxReady stxReady
  decide +kernel

theorem tcx_ready_L51 : swxReady true tcxL51 := by
  unfold swxReady stxReady
  decide +kernel

theorem tcx_ready_L52 : swxReady true tcxL52 := by
  unfold swxReady stxReady
  decide +kernel

#print axioms tcx_ready_L48
#print axioms tcx_ready_L49
#print axioms tcx_ready_L50
#print axioms tcx_ready_L51
#print axioms tcx_ready_L52

end FiveSeedForest
