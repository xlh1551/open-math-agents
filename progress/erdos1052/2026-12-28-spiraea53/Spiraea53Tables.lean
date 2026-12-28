import Spiraea53Data

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 6200

theorem sprx_ready_82 : sliReady sprx82 := by
  unfold sliReady
  decide +kernel

theorem sprx_ready_83 : sliReady sprx83 := by
  unfold sliReady
  decide +kernel

theorem sprx_ready_84 : sliReady sprx84 := by
  unfold sliReady
  decide +kernel

theorem sprx_ready_72 : sliReady sprx72 := by
  unfold sliReady
  decide +kernel

theorem sprx_ready : ∀ z ∈ sprxCases, sliReady z := by
  simp only [sprxCases, List.forall_mem_cons]
  exact ⟨sprx_ready_73, sprx_ready_76, sprx_ready_80, sprx_ready_81,
    sprx_ready_82, sprx_ready_83, sprx_ready_84, sprx_ready_72, by simp⟩

#print axioms sprx_ready_82
#print axioms sprx_ready_83
#print axioms sprx_ready_84
#print axioms sprx_ready_72
#print axioms sprx_ready

end FiveSeedForest
