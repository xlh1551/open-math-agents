import CytisusComplete
import DigitalisComplete

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 50000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000



open FiveNoFive FiveSuccessorCatalog

def diaRows (b : Bool) : List CytRow :=
  (cytRows b).filter fun x =>
    decide (dgtTests 53 b b x.1 x.2.1 (cytFlags b) x.2.2)

theorem dia_flags (b : Bool) : cwlFlags ⊆ cytFlags b := by
  cases b <;> decide +kernel

theorem dia_count (b : Bool) :
    (diaRows b).length = (if b then 25 else 14) ∧
    ((diaRows b).map Prod.fst).toFinset.card = (if b then 11 else 10) := by
  cases b <;> decide +kernel

theorem dia_check (b : Bool) : ∀ x ∈ diaRows b,
    x.2.1 = ∅ ∧ 5 ≤ x.2.2.card ∧ x.2.2.card ≤ 9 ∧
    1 ≤ x.1.2.2.1 ∧ (b = true → x.1.2.2.2.2 ≤ 5) ∧
    (b = false → 2 ≤ x.1.2.2.1 ∧ x.1.2.2.1 ≤ 3 ∧ 1 ≤ x.1.2.2.2.1) := by
  cases b <;> decide +kernel

#print axioms dia_flags
#print axioms dia_count
#print axioms dia_check

end FiveSeedForest
