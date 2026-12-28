import Tanacetum53Table1

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 6200

theorem tcx_ready_L24 : swxReady true tcxL24 := by
  unfold swxReady stxReady
  decide +kernel

theorem tcx_ready_L47 : swxReady true tcxL47 := by
  unfold swxReady stxReady
  decide +kernel

theorem tcx_ready_H45 : swxReady false tcxH45 := by
  unfold swxReady stxReady
  decide +kernel

theorem tcx_ready_H71 : swxReady false tcxH71 := by
  unfold swxReady stxReady
  decide +kernel

#print axioms tcx_ready_L24
#print axioms tcx_ready_L47
#print axioms tcx_ready_H45
#print axioms tcx_ready_H71

end FiveSeedForest
