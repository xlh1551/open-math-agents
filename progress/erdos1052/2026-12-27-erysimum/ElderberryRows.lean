import ElderberryFortyOne
import ElderberryLow
import ElderberryFiftyThree

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

theorem eld_excess (i a : Bool) :
    ∃ E : Finset ℕ, (∀ y ∈ E, eldExcluded i a y) ∧
      (∏ s ∈ eldA i a, (s:ℚ)/(s-1)) - (∑ y ∈ E, (1:ℚ)/y) ≤ eldR i a := by
  cases a
  · cases i
    · exact eld_excess_fifty_three
    exact eld_excess_forty_one
  cases i <;> exact eld_excess_low

#print axioms eld_excess

end FiveSeedForest
