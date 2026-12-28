import Thalictrum53Rows

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 20000

theorem thl_ready_A : sliReady thlA := by
  unfold sliReady
  decide +kernel

theorem thl_ready_B : sliReady thlB := by
  unfold sliReady
  decide +kernel

theorem thl_ready_C : sliReady thlC := by
  unfold sliReady
  decide +kernel

theorem thl_ready_D : sliReady thlD := by
  unfold sliReady
  decide +kernel

theorem thl_ready : ∀ y ∈ thlCases, sliReady y := by
  simp only [thlCases, List.forall_mem_cons]
  exact ⟨thl_ready_A, thl_ready_B, thl_ready_C, thl_ready_D, by simp⟩

#print axioms thl_ready_A
#print axioms thl_ready_B
#print axioms thl_ready_C
#print axioms thl_ready_D
#print axioms thl_ready

end FiveSeedForest
