import CytisusWalk

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000


-- The five disjoint slices cover the cost-eleven list.

set_option maxHeartbeats 200000000 in
theorem cyt_part0 (a : Bool) : ∀ v ∈ cymbSlice 0, ¬ cytMiss a v := by
  cases a <;> decide +kernel

set_option maxHeartbeats 200000000 in
theorem cyt_part1 (a : Bool) : ∀ v ∈ cymbSlice 1, ¬ cytMiss a v := by
  cases a <;> decide +kernel

set_option maxHeartbeats 200000000 in
theorem cyt_part2 (a : Bool) : ∀ v ∈ cymbSlice 2, ¬ cytMiss a v := by
  cases a <;> decide +kernel

set_option maxHeartbeats 200000000 in
theorem cyt_part3 (a : Bool) : ∀ v ∈ cymbSlice 3, ¬ cytMiss a v := by
  cases a <;> decide +kernel

set_option maxHeartbeats 200000000 in
theorem cyt_part4 (a : Bool) : ∀ v ∈ cymbSlice 4, ¬ cytMiss a v := by
  cases a <;> decide +kernel

theorem cyt_check (a : Bool) : ∀ v ∈ cmvVectors 11, ¬ cytMiss a v := by
  intro v hv
  have bound : cymBucket v ≤ 4 := by unfold cymBucket; split_ifs <;> omega
  have hit : v ∈ cymbSlice (cymBucket v) := List.mem_filter.mpr ⟨hv, decide_eq_true rfl⟩
  have casesK : cymBucket v = 0 ∨ cymBucket v = 1 ∨ cymBucket v = 2 ∨ cymBucket v = 3 ∨ cymBucket v = 4 := by omega
  rcases casesK with e|e|e|e|e
  · rw [e] at hit
    exact cyt_part0 a v hit
  · rw [e] at hit
    exact cyt_part1 a v hit
  · rw [e] at hit
    exact cyt_part2 a v hit
  · rw [e] at hit
    exact cyt_part3 a v hit
  · rw [e] at hit
    exact cyt_part4 a v hit

#print axioms cyt_part0
#print axioms cyt_part1
#print axioms cyt_part2
#print axioms cyt_part3
#print axioms cyt_part4
#print axioms cyt_check

end FiveSeedForest
