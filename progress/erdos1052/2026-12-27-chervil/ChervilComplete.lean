import ChervilTable

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {n : ℕ} {S : Finset ℕ}

-- Omission flags record only the membership facts already known.
theorem chv_complete (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 4)
    {seven thirtyOne : Bool} (h7 : seven = true → 7 ∈ crdOutside n S)
    (h31 : thirtyOne = true → 31 ∈ crdOutside n S) :
    let T := sourceForest n S 2
    let M := aubOdd S T
    let m := padicValNat 2 n + 1 - charge T 2
    ∃ t : ℕ, (t = 41 ∨ t = 53) ∧ S = crlLabels t ∧ (M,m) ∈ chvTable t seven thirtyOne := by
  intro T M m
  obtain ⟨t, ht, shape⟩ : ∃ t : ℕ, (t = 41 ∨ t = 53) ∧ S = crlLabels t := by
    rcases D.shape with h|h
    · exact ⟨41, Or.inl rfl, h⟩
    exact ⟨53, Or.inr rfl, h⟩
  let v := chvVector T t
  have four : oddCost (crlLabels t) T = 4 := by rw [←shape]; exact cost
  obtain ⟨mem, prod, weight⟩ := chv_expand ht T four
  rw [←shape] at prod weight
  change chvProduct t v = M at prod
  change chvWeight t v = ∏ s ∈ S, ctrFactor s (charge T s) at weight
  have index : m = Nat.log2 M + 1 := chv_index D
  have test : chvValid t seven thirtyOne v := by
    dsimp only [chvValid]
    rw [prod, weight, ←index]
    exact ⟨chv_lower D, chv_upper D large h7 h31⟩
  have pair := chv_lookup ht seven thirtyOne v mem test
  rw [chvPair, prod, ←index] at pair
  exact ⟨t, ht, shape, pair⟩

#print axioms chv_complete

end FiveSeedForest
