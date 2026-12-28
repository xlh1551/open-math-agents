import Swertia53Run1

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 6200

theorem swx_ready (b : Bool) : ∀ z ∈ swxCases b, swxReady b z := by
  cases b
  · change ∀ z ∈ swxHigh, swxReady false z
    simp only [swxHigh, List.forall_mem_cons]
    exact ⟨swx_ready_H20, swx_ready_H24, swx_ready_H37, swx_ready_H49, swx_ready_H51, swx_ready_H66, by simp⟩
  · change ∀ z ∈ swxLow, swxReady true z
    simp only [swxLow, List.forall_mem_cons]
    exact ⟨swx_ready_L39, by simp⟩

theorem swx_test (b : Bool) : ∀ z ∈ swxCases b, swxCheck b z = true := by
  cases b
  · change ∀ z ∈ swxHigh, swxCheck false z = true
    simp only [swxHigh, List.forall_mem_cons]
    exact ⟨swx_test_H20, swx_test_H24, swx_test_H37, swx_test_H49, swx_test_H51, swx_test_H66, by simp⟩
  · change ∀ z ∈ swxLow, swxCheck true z = true
    simp only [swxLow, List.forall_mem_cons]
    exact ⟨swx_test_L39, by simp⟩

/-- A cost of thirteen requires positive charge at 79 in both branches. -/
theorem swx_complete {n : ℕ} {S : Finset ℕ} (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13) :
    1 ≤ charge (sourceForest n S 2) 79 := by
  let b : Bool := decide (n.factorization 11 = 2)
  have ha : b = true ↔ n.factorization 11 = 2 := by simp [b]
  obtain ⟨_, hit, keep, _⟩ :=
    swx_select D large cost ha (swxCases b) (swx_ready b) (swx_test b)
  exact swx_last b _ hit (sccx_complete D large cost) keep

#print axioms swx_ready
#print axioms swx_test
#print axioms swx_complete

end FiveSeedForest
