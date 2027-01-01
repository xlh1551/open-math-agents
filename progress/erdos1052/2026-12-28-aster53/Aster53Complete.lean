import Aster53Exclude

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 20000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 20000

variable {n : ℕ} {S : Finset ℕ}

theorem axp_test : axpTest := by
  intro s sm t tm p pm k pos cap
  obtain ⟨lo,hi⟩ := mem_Ico.mp tm
  exact axp_exclude sm lo hi pm pos cap

#print axioms axp_test

theorem axp_complete (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13) (at60 : kdnM n S = 60) :
    (∑ s ∈ S, ((n.factorization s).divMaxPow 2).divisors.card) ≤ 14 :=
  axp_bound D large cost at60 axp_test

#print axioms axp_complete

theorem axp_raise (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13)
    (many : 14 < ∑ s ∈ S, ((n.factorization s).divMaxPow 2).divisors.card) :
    61 ≤ kdnM n S := by
  have ne : kdnM n S ≠ 60 := fun at60 =>
    many.not_ge (axp_complete D large cost at60)
  exact Nat.lt_of_le_of_ne (thl_complete D large cost) (Ne.symm ne)

#print axioms axp_raise

end FiveSeedForest
