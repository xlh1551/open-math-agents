import CloverFiftyThree

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {n : ℕ} {S : Finset ℕ}

theorem clv_excess (D : Data n S) :
    ∃ E : Finset ℕ,
      (∀ y ∈ E, 0 < y ∧ 2 ∣ y ∧ y.primeFactors ⊆ insert 2 S ∧
        (8192 < y → y % 6 = 2 → ¬ (y-1).Prime)) ∧
      (∏ s ∈ S, (s:ℚ)/(s-1)) - (∑ y ∈ E, (1:ℚ)/y) ≤
        (if 41 ∈ S then (147:ℚ)/100000 else 142/100000) := by
  rcases D.shape with h|h
  · rw [h, if_pos (by decide)]
    exact clv_excess41
  rw [h, if_neg (by decide)]
  exact clv_excess53

#print axioms clv_excess

end FiveSeedForest
