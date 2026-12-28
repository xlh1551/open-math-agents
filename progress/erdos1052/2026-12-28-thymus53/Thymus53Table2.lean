import Thymus53Table1

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 20000

theorem tmx_ready_G : swxReady false tmxG := by
  unfold swxReady stxReady
  decide +kernel

theorem tmx_ready_H : swxReady false tmxH := by
  unfold swxReady stxReady
  decide +kernel

theorem tmx_ready_I : swxReady false tmxI := by
  unfold swxReady stxReady
  decide +kernel

theorem tmx_ready_J : swxReady false tmxJ := by
  unfold swxReady stxReady
  decide +kernel

#print axioms tmx_ready_G
#print axioms tmx_ready_H
#print axioms tmx_ready_I
#print axioms tmx_ready_J

end FiveSeedForest
