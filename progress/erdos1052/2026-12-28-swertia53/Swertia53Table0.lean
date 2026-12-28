import Swertia53Rows

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 6200

theorem swx_ready_L39 : swxReady true swxL39 := by
  unfold swxReady stxReady
  decide +kernel

theorem swx_ready_H20 : swxReady false swxH20 := by
  unfold swxReady stxReady
  decide +kernel

theorem swx_ready_H24 : swxReady false swxH24 := by
  unfold swxReady stxReady
  decide +kernel

theorem swx_ready_H37 : swxReady false swxH37 := by
  unfold swxReady stxReady
  decide +kernel

#print axioms swx_ready_L39
#print axioms swx_ready_H20
#print axioms swx_ready_H24
#print axioms swx_ready_H37

end FiveSeedForest
