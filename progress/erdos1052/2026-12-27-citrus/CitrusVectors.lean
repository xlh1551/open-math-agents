import CitrusJoint

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

def cleVectors : List ChvVector :=
  (List.range 6).flatMap fun a =>
    (List.range (6-a)).flatMap fun b =>
      (List.range (6-a-b)).flatMap fun c =>
        (List.range (6-a-b-c)).map fun d => (a,b,c,d,5-a-b-c-d)

theorem cle_mem {a b c d f : ℕ} (sum : a + (b + (c + (d + f))) = 5) :
    (a,b,c,d,f) ∈ cleVectors := by
  refine List.mem_flatMap.mpr ⟨a, List.mem_range.mpr (by omega), ?_⟩
  refine List.mem_flatMap.mpr ⟨b, List.mem_range.mpr (by omega), ?_⟩
  refine List.mem_flatMap.mpr ⟨c, List.mem_range.mpr (by omega), ?_⟩
  refine List.mem_map.mpr ⟨d, List.mem_range.mpr (by omega), ?_⟩
  rw [show 5-a-b-c-d = f by omega]

def cleWeight (t : ℕ) (v : ChvVector) : ℚ :=
  clkFactor 11 v.1 * (clkFactor 17 v.2.1 * (clkFactor 19 v.2.2.1 *
    (clkFactor t v.2.2.2.1 * clkFactor 79 v.2.2.2.2)))

abbrev cleValid (t : ℕ) (a : Bool) (v : ChvVector) : Prop :=
  let M := chvProduct t v
  let m := Nat.log2 M + 1
  2 * 2^m < 3 * M ∧
    cisBound a * (citBase (crlLabels t) * cleWeight t v) ≤ chrL true ^ m * cinU a

theorem cle_expand {t : ℕ} (ht : t = 41 ∨ t = 53) (T : Finset ℕ)
    (cost : oddCost (crlLabels t) T = 5) :
    let v := chvVector T t
    v ∈ cleVectors ∧ chvProduct t v = aubOdd (crlLabels t) T ∧
      cleWeight t v = ∏ s ∈ crlLabels t, clkFactor s (charge T s) := by
  intro v
  refine ⟨cle_mem ?_, ?_, ?_⟩
  · rcases ht with rfl|rfl <;> simpa [oddCost, crlLabels] using cost
  · rcases ht with rfl|rfl <;> simp [v, chvProduct, chvVector, aubOdd, crlLabels]
  · rcases ht with rfl|rfl <;> simp [v, cleWeight, chvVector, crlLabels]

#print axioms cle_mem
#print axioms cle_expand

end FiveSeedForest
