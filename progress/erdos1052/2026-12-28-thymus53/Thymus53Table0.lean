import Thymus53Transfer

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 20000

theorem tmx_ready_A : swxReady true tmxA := by
  unfold swxReady stxReady
  decide +kernel

theorem tmx_ready_B : swxReady true tmxB := by
  unfold swxReady stxReady
  decide +kernel

#print axioms tmx_ready_A
#print axioms tmx_ready_B

end FiveSeedForest
