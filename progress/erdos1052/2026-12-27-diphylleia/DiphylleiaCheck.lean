import DiphylleiaRows

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 50000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

theorem dpl_check (b : Bool) : ∀ x ∈ dmlRows b,
    dplMiss b x.1 (dplLater b) x.2.2 = false := by
  cases b <;> decide +kernel

def dplProject (b : Bool) (x : DplRow) : DplRow := (x.1, x.2 ∩ cytFlags b)

theorem dpl_sizes (b : Bool) :
    (dplLater b).length = 19 ∧
    (dplRows b).length = (if b then 32 else 18) ∧
    ((dplRows b).map (dplProject b)).toFinset.card = (if b then 13 else 9) ∧
    ((dplRows b).map Prod.fst).toFinset.card = (if b then 6 else 7) := by
  cases b <;> decide +kernel

theorem dpl_limits (b : Bool) : ∀ x ∈ dplRows b,
    let g := fun s => crwH 53 x.1 s - cypDebit false x.2 s
    dplFits x.1 x.2 ∧ g 11 = 0 ∧ g 17 ≤ 1 ∧ g 19 ≤ 2 ∧ g 53 ≤ 5 ∧ g 79 ≤ 5 := by
  cases b <;> decide +kernel

#print axioms dpl_check
#print axioms dpl_sizes
#print axioms dpl_limits

end FiveSeedForest
