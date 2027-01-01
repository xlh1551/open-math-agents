import Astilbe53Extra

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 20000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 20000

variable {n : ℕ} {S : Finset ℕ}

/-- Fourteen indices would force a cube, providing the three
additional qualifying indices that contradict this count. -/
theorem atb_complete (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13) (at60 : kdnM n S = 60) :
    (∑ s ∈ S, ((n.factorization s).divMaxPow 2).divisors.card) ≤ 13 := by
  by_contra! many
  have high : 14 ≤ (acnPairs n S).card := by rwa [ant_card D]
  obtain ⟨s,sm,k,pr,dv⟩ := atb_cube D large cost at60 high
  exact many.not_ge (ant_three D large cost at60 (atb_three D large cost at60 sm pr dv))

#print axioms atb_complete

theorem atb_raise (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13)
    (many : 13 < ∑ s ∈ S, ((n.factorization s).divMaxPow 2).divisors.card) :
    61 ≤ kdnM n S := by
  have ne : kdnM n S ≠ 60 := fun at60 =>
    many.not_ge (atb_complete D large cost at60)
  exact Nat.lt_of_le_of_ne (thl_complete D large cost) (Ne.symm ne)

#print axioms atb_raise

end FiveSeedForest
