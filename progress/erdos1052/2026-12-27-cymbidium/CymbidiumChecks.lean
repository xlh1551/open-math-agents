import CymbidiumVectors

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000


def cymbSlice (k : ℕ) := (cmvVectors 11).filter fun v => decide (cymBucket v = k)

set_option maxHeartbeats 200000000 in
theorem cymb_part0 (a : Bool) : ∀ v ∈ cymbSlice 0, ¬ cymbValid 41 a a v := by
  cases a <;> decide +kernel

set_option maxHeartbeats 200000000 in
theorem cymb_part1 (a : Bool) : ∀ v ∈ cymbSlice 1, ¬ cymbValid 41 a a v := by
  cases a <;> decide +kernel

set_option maxHeartbeats 200000000 in
theorem cymb_part2 (a : Bool) : ∀ v ∈ cymbSlice 2, ¬ cymbValid 41 a a v := by
  cases a <;> decide +kernel

set_option maxHeartbeats 200000000 in
theorem cymb_part3 (a : Bool) : ∀ v ∈ cymbSlice 3, ¬ cymbValid 41 a a v := by
  cases a <;> decide +kernel

set_option maxHeartbeats 200000000 in
theorem cymb_part4 (a : Bool) : ∀ v ∈ cymbSlice 4, ¬ cymbValid 41 a a v := by
  cases a <;> decide +kernel

theorem cymb_heavy (a : Bool) : ∀ v ∈ cmvVectors 11, ¬ cymbValid 41 a a v := by
  intro v hv
  have bound : cymBucket v ≤ 4 := by unfold cymBucket; split_ifs <;> omega
  have hit : v ∈ cymbSlice (cymBucket v) := List.mem_filter.mpr ⟨hv, decide_eq_true rfl⟩
  have casesK : cymBucket v = 0 ∨ cymBucket v = 1 ∨ cymBucket v = 2 ∨ cymBucket v = 3 ∨ cymBucket v = 4 := by omega
  rcases casesK with e|e|e|e|e
  · rw [e] at hit
    exact cymb_part0 a v hit
  · rw [e] at hit
    exact cymb_part1 a v hit
  · rw [e] at hit
    exact cymb_part2 a v hit
  · rw [e] at hit
    exact cymb_part3 a v hit
  · rw [e] at hit
    exact cymb_part4 a v hit

set_option maxHeartbeats 200000000 in
theorem cymb_middle {t : ℕ} (ht : t = 41 ∨ t = 53) :
    ∀ v ∈ cmvVectors 11, ¬ cypdInitial t false true v := by
  rcases ht with rfl|rfl <;> decide +kernel

#print axioms cymb_part0
#print axioms cymb_part1
#print axioms cymb_part2
#print axioms cymb_part3
#print axioms cymb_part4
#print axioms cymb_heavy
#print axioms cymb_middle

end FiveSeedForest
