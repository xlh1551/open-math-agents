import Thymus53Table0

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 20000

theorem tmx_ready_C : swxReady true tmxC := by
  unfold swxReady stxReady
  decide +kernel

theorem tmx_ready_D : swxReady true tmxD := by
  unfold swxReady stxReady
  decide +kernel

theorem tmx_ready_E : swxReady false tmxE := by
  unfold swxReady stxReady
  decide +kernel

theorem tmx_ready_F : swxReady false tmxF := by
  unfold swxReady stxReady
  decide +kernel

#print axioms tmx_ready_C
#print axioms tmx_ready_D
#print axioms tmx_ready_E
#print axioms tmx_ready_F

end FiveSeedForest
