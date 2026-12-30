import Ajuga53Sound

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 10000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 20000

variable {n : ℕ} {S : Finset ℕ}

/-- At index 60 twenty ordinary roots would leave no possible ordered
continuation of the small-prime catalogue. -/
theorem aju_roots (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13) (at60 : kdnM n S = 60) :
    ((crdOutside n S \ S).filter (yrrRoot n S)).card ≤ 19 := by
  apply aju_bound (k := 19) (f := 3) D large cost at60
  intro p
  rcases aju_side p with even | odd
  · rw [even]
    exact aju_even
  rw [odd]
  exact aju_odd

theorem aju_complete (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13) (at60 : kdnM n S = 60) :
    (∑ s ∈ S, ((n.factorization s).divMaxPow 2).divisors.card) ≤ 19 :=
  (acn_divisors D large (scl_equality D large cost).1).trans (aju_roots D large cost at60)

theorem aju_raise (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13)
    (many : 19 < ∑ s ∈ S, ((n.factorization s).divMaxPow 2).divisors.card) :
    61 ≤ kdnM n S := by
  have ne : kdnM n S ≠ 60 := fun at60 => many.not_ge (aju_complete D large cost at60)
  exact Nat.lt_of_le_of_ne (thl_complete D large cost) (Ne.symm ne)

#print axioms aju_roots
#print axioms aju_complete
#print axioms aju_raise

end FiveSeedForest
