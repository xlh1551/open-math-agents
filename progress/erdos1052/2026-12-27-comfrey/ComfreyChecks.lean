import ComfreyVectors

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

-- Exact rational comparison for every charge vector on both supports.
set_option maxHeartbeats 96000000 in
theorem cmv_check {k t : ℕ} (ht : t = 41 ∨ t = 53) (hk : k = 6 ∨ k = 7) (a : Bool) :
    ∀ v ∈ cmvVectors k, ¬ cmvValid t a v := by
  rcases ht with rfl|rfl <;> rcases hk with rfl|rfl <;> cases a <;> decide +kernel

#print axioms cmv_check

end FiveSeedForest
