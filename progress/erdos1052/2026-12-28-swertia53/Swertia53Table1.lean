import Swertia53Table0

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 6200

theorem swx_ready_H49 : swxReady false swxH49 := by
  unfold swxReady stxReady
  decide +kernel

theorem swx_ready_H51 : swxReady false swxH51 := by
  unfold swxReady stxReady
  decide +kernel

theorem swx_ready_H66 : swxReady false swxH66 := by
  unfold swxReady stxReady
  decide +kernel

#print axioms swx_ready_H49
#print axioms swx_ready_H51
#print axioms swx_ready_H66

end FiveSeedForest
