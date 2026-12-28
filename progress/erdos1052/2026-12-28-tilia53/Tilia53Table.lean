import Tilia53Rows

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 20000

theorem tlx_ready_R : swxReady true tlxR := by
  unfold swxReady stxReady
  decide +kernel

theorem tlx_ready_S : swxReady true tlxS := by
  unfold swxReady stxReady
  decide +kernel

theorem tlx_ready (b : Bool) : ∀ z ∈ tlxCases b, swxReady b z := by
  cases b
  · simp [tlxCases]
  change ∀ z ∈ [tlxR,tlxS], swxReady true z
  simp only [List.forall_mem_cons]
  exact ⟨tlx_ready_R, tlx_ready_S, by simp⟩

#print axioms tlx_ready_R
#print axioms tlx_ready_S
#print axioms tlx_ready

end FiveSeedForest
