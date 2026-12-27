import CornflowerJoint

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

def cfvWeight (t : ℕ) (v : ChvVector) : ℚ :=
  cfzFactor 11 v.1 * (cfzFactor 17 v.2.1 * (cfzFactor 19 v.2.2.1 *
    (cfzFactor t v.2.2.2.1 * cfzFactor 79 v.2.2.2.2)))

abbrev cfvValid (t : ℕ) (a : Bool) (v : ChvVector) : Prop :=
  let M := chvProduct t v
  let m := Nat.log2 M + 1
  2 * 2^m < 3 * M ∧
    cflBound a * (cfyBase (crlLabels t) a * cfvWeight t v) ≤ cdrL true ^ m * cinU a

theorem cfv_expand {k t : ℕ} (ht : t = 41 ∨ t = 53) (T : Finset ℕ)
    (cost : oddCost (crlLabels t) T = k) :
    let v := chvVector T t
    v ∈ cmvVectors k ∧ chvProduct t v = aubOdd (crlLabels t) T ∧
      cfvWeight t v = ∏ s ∈ crlLabels t, cfzFactor s (charge T s) := by
  intro v
  refine ⟨cmv_mem ?_, ?_, ?_⟩
  · rcases ht with rfl|rfl <;> simpa [oddCost, crlLabels] using cost
  · rcases ht with rfl|rfl <;> simp [v, chvProduct, chvVector, aubOdd, crlLabels]
  · rcases ht with rfl|rfl <;> simp [v, cfvWeight, chvVector, crlLabels]

#print axioms cfv_expand

end FiveSeedForest
