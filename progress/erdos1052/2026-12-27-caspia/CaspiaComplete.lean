import CaspiaSound

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000


variable {n : ℕ} {S : Finset ℕ}

theorem csp_exclude (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (high : ∀ s ∈ S.erase 11, 256 ∣ n.factorization s) :
    oddCost S (sourceForest n S 2) ≠ 3 := by
  intro cost
  obtain ⟨t, ht, shape, pair⟩ := crl_start D large cost
  apply csp_live D large cost high shape ht 10
  rcases ht with rfl | rfl
  · exact csp_table41 _ pair
  exact csp_table53 _ pair

theorem csp_complete (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (high : ∀ s ∈ S.erase 11, 256 ∣ n.factorization s) :
    4 ≤ oddCost S (sourceForest n S 2) := by
  have prior : 3 ≤ oddCost S (sourceForest n S 2) := (avn_complete D large).1
  have stricter := csp_exclude D large high
  omega

#print axioms csp_exclude
#print axioms csp_complete

end FiveSeedForest
