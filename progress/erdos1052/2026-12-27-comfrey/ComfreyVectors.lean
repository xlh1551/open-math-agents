import ComfreyJoint

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

def cmvVectors (k : ℕ) : List ChvVector :=
  (List.range (k+1)).flatMap fun a =>
    (List.range (k+1-a)).flatMap fun b =>
      (List.range (k+1-a-b)).flatMap fun c =>
        (List.range (k+1-a-b-c)).map fun d => (a,b,c,d,k-a-b-c-d)

theorem cmv_mem {k a b c d f : ℕ} (sum : a + (b + (c + (d + f))) = k) :
    (a,b,c,d,f) ∈ cmvVectors k := by
  refine List.mem_flatMap.mpr ⟨a, List.mem_range.mpr (by omega), ?_⟩
  refine List.mem_flatMap.mpr ⟨b, List.mem_range.mpr (by omega), ?_⟩
  refine List.mem_flatMap.mpr ⟨c, List.mem_range.mpr (by omega), ?_⟩
  refine List.mem_map.mpr ⟨d, List.mem_range.mpr (by omega), ?_⟩
  rw [show k-a-b-c-d = f by omega]

def cmvWeight (t : ℕ) (v : ChvVector) : ℚ :=
  cmzFactor 11 v.1 * (cmzFactor 17 v.2.1 * (cmzFactor 19 v.2.2.1 *
    (cmzFactor t v.2.2.2.1 * cmzFactor 79 v.2.2.2.2)))

abbrev cmvValid (t : ℕ) (a : Bool) (v : ChvVector) : Prop :=
  let M := chvProduct t v
  let m := Nat.log2 M + 1
  2 * 2^m < 3 * M ∧
    cmfBound a * (cmyBase a * cmvWeight t v) ≤ cmbL true ^ m * cinU a

theorem cmv_expand {k t : ℕ} (ht : t = 41 ∨ t = 53) (T : Finset ℕ)
    (cost : oddCost (crlLabels t) T = k) :
    let v := chvVector T t
    v ∈ cmvVectors k ∧ chvProduct t v = aubOdd (crlLabels t) T ∧
      cmvWeight t v = ∏ s ∈ crlLabels t, cmzFactor s (charge T s) := by
  intro v
  refine ⟨cmv_mem ?_, ?_, ?_⟩
  · rcases ht with rfl|rfl <;> simpa [oddCost, crlLabels] using cost
  · rcases ht with rfl|rfl <;> simp [v, chvProduct, chvVector, aubOdd, crlLabels]
  · rcases ht with rfl|rfl <;> simp [v, cmvWeight, chvVector, crlLabels]

#print axioms cmv_mem
#print axioms cmv_expand

end FiveSeedForest
