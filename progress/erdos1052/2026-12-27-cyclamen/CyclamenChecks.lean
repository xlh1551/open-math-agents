import CyclamenVectors

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000


def cymBucket (v : ChvVector) : ℕ :=
  if v.1 ≥ 2 then 4 else 2*v.1 + (if v.2.1 ≤ 2 then 0 else 1)

def cymSlice (k : ℕ) := (cmvVectors 10).filter fun v => decide (cymBucket v = k)

set_option maxHeartbeats 200000000 in
theorem cym_part0 (a : Bool) : ∀ v ∈ cymSlice 0, ¬ cymValid 53 a a v := by
  cases a <;> decide +kernel

set_option maxHeartbeats 200000000 in
theorem cym_part1 (a : Bool) : ∀ v ∈ cymSlice 1, ¬ cymValid 53 a a v := by
  cases a <;> decide +kernel

set_option maxHeartbeats 200000000 in
theorem cym_part2 (a : Bool) : ∀ v ∈ cymSlice 2, ¬ cymValid 53 a a v := by
  cases a <;> decide +kernel

set_option maxHeartbeats 200000000 in
theorem cym_part3 (a : Bool) : ∀ v ∈ cymSlice 3, ¬ cymValid 53 a a v := by
  cases a <;> decide +kernel

set_option maxHeartbeats 200000000 in
theorem cym_part4 (a : Bool) : ∀ v ∈ cymSlice 4, ¬ cymValid 53 a a v := by
  cases a <;> decide +kernel

theorem cym_heavy (a : Bool) : ∀ v ∈ cmvVectors 10, ¬ cymValid 53 a a v := by
  intro v hv
  have bound : cymBucket v ≤ 4 := by unfold cymBucket; split_ifs <;> omega
  have hit : v ∈ cymSlice (cymBucket v) := List.mem_filter.mpr ⟨hv, decide_eq_true rfl⟩
  have casesK : cymBucket v = 0 ∨ cymBucket v = 1 ∨ cymBucket v = 2 ∨ cymBucket v = 3 ∨ cymBucket v = 4 := by omega
  rcases casesK with e|e|e|e|e
  · rw [e] at hit
    exact cym_part0 a v hit
  · rw [e] at hit
    exact cym_part1 a v hit
  · rw [e] at hit
    exact cym_part2 a v hit
  · rw [e] at hit
    exact cym_part3 a v hit
  · rw [e] at hit
    exact cym_part4 a v hit

set_option maxHeartbeats 200000000 in
theorem cym_check {t : ℕ} (ht : t = 41 ∨ t = 53) (a b : Bool)
    (valid : a = true → b = true) :
    ∀ v ∈ cmvVectors 10, ¬ cymValid t a b v := by
  have comb : a = false ∧ b = false ∨ a = false ∧ b = true ∨ a = true ∧ b = true := by
    cases a <;> cases b <;> simp_all
  rcases ht with rfl|rfl <;> rcases comb with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact cym_heavy false
  · decide +kernel
  · exact cym_heavy true

#print axioms cym_part0
#print axioms cym_part1
#print axioms cym_part2
#print axioms cym_part3
#print axioms cym_part4
#print axioms cym_heavy
#print axioms cym_check

end FiveSeedForest
