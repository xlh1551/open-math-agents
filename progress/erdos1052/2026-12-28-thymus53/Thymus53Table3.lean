import Thymus53Table2

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 20000

theorem tmx_ready_K : swxReady false tmxK := by
  unfold swxReady stxReady
  decide +kernel

theorem tmx_ready_L : swxReady false tmxL := by
  unfold swxReady stxReady
  decide +kernel

theorem tmx_ready_M : swxReady false tmxM := by
  unfold swxReady stxReady
  decide +kernel

theorem tmx_ready_N : swxReady false tmxN := by
  unfold swxReady stxReady
  decide +kernel

#print axioms tmx_ready_K
#print axioms tmx_ready_L
#print axioms tmx_ready_M
#print axioms tmx_ready_N

end FiveSeedForest
