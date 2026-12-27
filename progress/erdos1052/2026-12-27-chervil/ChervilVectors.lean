import ChervilPrice

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {n : ℕ} {S : Finset ℕ}

abbrev ChvVector := ℕ × ℕ × ℕ × ℕ × ℕ

def chvVectors : List ChvVector :=
  (List.range 5).flatMap fun a =>
    (List.range (5-a)).flatMap fun b =>
      (List.range (5-a-b)).flatMap fun c =>
        (List.range (5-a-b-c)).map fun d => (a,b,c,d,4-a-b-c-d)

theorem chv_mem {a b c d f : ℕ} (sum : a + (b + (c + (d + f))) = 4) :
    (a,b,c,d,f) ∈ chvVectors := by
  refine List.mem_flatMap.mpr ⟨a, List.mem_range.mpr (by omega), ?_⟩
  refine List.mem_flatMap.mpr ⟨b, List.mem_range.mpr (by omega), ?_⟩
  refine List.mem_flatMap.mpr ⟨c, List.mem_range.mpr (by omega), ?_⟩
  refine List.mem_map.mpr ⟨d, List.mem_range.mpr (by omega), ?_⟩
  rw [show 4-a-b-c-d = f by omega]

def chvVector (T : Finset ℕ) (t : ℕ) : ChvVector :=
  (charge T 11, charge T 17, charge T 19, charge T t, charge T 79)

def chvProduct (t : ℕ) (v : ChvVector) : ℕ :=
  11^v.1 * (17^v.2.1 * (19^v.2.2.1 * (t^v.2.2.2.1 * 79^v.2.2.2.2)))

def chvWeight (t : ℕ) (v : ChvVector) : ℚ :=
  ctrFactor 11 v.1 * (ctrFactor 17 v.2.1 * (ctrFactor 19 v.2.2.1 *
    (ctrFactor t v.2.2.2.1 * ctrFactor 79 v.2.2.2.2)))

def chvPair (t : ℕ) (v : ChvVector) : ℕ × ℕ :=
  (chvProduct t v, Nat.log2 (chvProduct t v) + 1)

abbrev chvValid (t : ℕ) (seven thirtyOne : Bool) (v : ChvVector) : Prop :=
  let M := chvProduct t v
  let m := Nat.log2 M + 1
  2 * 2^m < 3 * M ∧
    (3:ℚ) * M * (ctrFloor seven thirtyOne * chvWeight t v) * 2^17 ≤ 2 * 2^m * (2^17+1)

theorem chv_expand {t : ℕ} (ht : t = 41 ∨ t = 53) (T : Finset ℕ)
    (cost : oddCost (crlLabels t) T = 4) :
    let v := chvVector T t
    v ∈ chvVectors ∧ chvProduct t v = aubOdd (crlLabels t) T ∧
      chvWeight t v = ∏ s ∈ crlLabels t, ctrFactor s (charge T s) := by
  intro v
  refine ⟨chv_mem ?_, ?_, ?_⟩
  · rcases ht with rfl|rfl <;> simpa [oddCost, crlLabels] using cost
  · rcases ht with rfl|rfl <;> simp [v, chvProduct, chvVector, aubOdd, crlLabels]
  · rcases ht with rfl|rfl <;> simp [v, chvWeight, chvVector, crlLabels]

#print axioms chv_mem
#print axioms chv_expand

end FiveSeedForest
