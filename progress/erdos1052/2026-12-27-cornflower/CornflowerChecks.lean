import CornflowerVectors

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

-- Exact rational comparison for every charge vector on both supports.
set_option maxHeartbeats 96000000 in
theorem cfv_check {t : ℕ} (ht : t = 41 ∨ t = 53) (a : Bool) :
    ∀ v ∈ cmvVectors 8, ¬ cfvValid t a v := by
  rcases ht with rfl|rfl <;> cases a <;> decide +kernel

#print axioms cfv_check

end FiveSeedForest
