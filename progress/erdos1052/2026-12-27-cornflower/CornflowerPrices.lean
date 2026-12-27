import CornflowerPaid

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {n s : ℕ} {S : Finset ℕ}

/-- Portion of the loss at a terminal that must still be charged when it
lies on the binary side. The common factor cfyB is accounted for once. -/
def cfzA (q : ℕ) : ℚ := min 1 (cdrY false q / cfyB q)

-- Earlier prices can each apply at just one terminal.
def cfzTiers : ℕ → List (ℕ × ℚ)
  | 11 => [(43, 999491/1000000)]
  | 17 => [(271, 999148/1000000), (1087, 999258/1000000), (67, 999276/1000000)]
  | 19 => [(607, 999241/1000000)]
  | 41 => [(163, 999355/1000000)]
  | 53 => [(3391, 999548/1000000)]
  | 79 => [(157, 999327/1000000), (631, 999591/1000000)]
  | _ => []

def cfzLater : ℕ → ℚ
  | 11 => 999493/1000000
  | 17 => 999346/1000000
  | 19 => 999371/1000000
  | 41 => 999576/1000000
  | 53 => 999577/1000000
  | 79 => 999755/1000000
  | _ => 1

def cfzFactor (s i : ℕ) : ℚ := cftCost (cfzLater s) (cfzTiers s) i

theorem cfz_table (D : Data n S) (sm : s ∈ S) :
    cftGood (cfzLater s) (cfzTiers s) = true := by
  rcases ctr_cases D sm with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

theorem cfz_tail (D : Data n S) (sm : s ∈ S) :
    cfzLater s ≤ 1-2*((1:ℚ)/8192) := by
  rcases ctr_cases D sm with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

abbrev cfzTest (s q : ℕ) : Prop :=
  s ∣ q+1 → cftPrice (cfzLater s) (cfzTiers s) q * cfyB q ≤ cdrY false q

set_option maxHeartbeats 24000000 in
theorem cfz_check (D : Data n S) (sm : s ∈ S) : ∀ q ∈ citList, cfzTest s q := by
  rcases ctr_cases D sm with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

#print axioms cfz_table
#print axioms cfz_tail
#print axioms cfz_check

end FiveSeedForest
