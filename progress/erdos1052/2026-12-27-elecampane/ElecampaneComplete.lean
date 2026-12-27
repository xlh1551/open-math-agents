import ElecampaneBound

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {n : ℕ} {S : Finset ℕ}

theorem elc_gap (a : Bool) : elcU a < elcLower a := by
  have nd : (elcList a).Nodup := by cases a <;> decide +kernel
  rw [elcLower, elcZ, List.prod_toFinset _ nd]
  cases a <;> decide +kernel

/-- On support 41 the two comparisons exclude every exponent at 11
congruent to two modulo four, independently of the binary cost. -/
theorem elc_four (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (e : S = crlLabels 41) : 4 ∣ n.factorization 11 := by
  by_contra hb
  let a := decide (n.factorization 11 = 2)
  have ha : a = true ↔ n.factorization 11 = 2 := decide_eq_true_iff
  exact (elc_gap a).not_ge ((elc_lower D large e hb ha).trans (elc_upper D large hb ha))

theorem elc_complete (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (e : S = crlLabels 41) : 2048 ∣ n.factorization 11 :=
  cne_extra D (elc_four D large e)

#print axioms elc_gap
#print axioms elc_four
#print axioms elc_complete

end FiveSeedForest
