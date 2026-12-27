import EdraianthusLow5
import EdraianthusLow6
import EdraianthusHigh1
import EdraianthusLow3
import EdraianthusLow1
import EdraianthusLow4
import EdraianthusLow2

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {n : ℕ} {S : Finset ℕ} {b : Bool}

theorem edw_cases (b : Bool) (x : DplRow) (row : x ∈ dryRows b) :
    eclSearch b x.1 (eclRows b x.2) ≠ true := by
  cases b
  · change x ∈ dryHigh at row
    rw [dryHigh, List.mem_singleton] at row
    subst x
    exact edw_no_high1
  change x ∈ dryLow at row
  simp only [dryLow, List.mem_cons, List.not_mem_nil, or_false] at row
  rcases row with rfl|rfl|rfl|rfl|rfl|rfl
  · exact edw_no_low1
  · exact edw_no_low2
  · exact edw_no_low3
  · exact edw_no_low4
  · exact edw_no_low5
  exact edw_no_low6

theorem edw_exclude (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 11)
    (hb : b = true ↔ ¬4 ∣ n.factorization 11) : False := by
  obtain ⟨row, tests, sep, cover, asc⟩ := ecl_table D large cost hb
  exact edw_cases b _ row (ecl_search tests sep cover asc)

/-- All binary forests in this branch have odd cost at least twelve. -/
theorem edw_complete (D : Data n S) (large : 17 ≤ padicValNat 2 n) :
    12 ≤ oddCost S (sourceForest n S 2) := by
  have prev := cym_complete D large
  by_contra! bad
  have cost : oddCost S (sourceForest n S 2) = 11 := by omega
  by_cases h : 4 ∣ n.factorization 11
  · exact edw_exclude (b := false) D large cost (by simp [h])
  exact edw_exclude (b := true) D large cost (by simp [h])

#print axioms edw_cases
#print axioms edw_exclude
#print axioms edw_complete

end FiveSeedForest
