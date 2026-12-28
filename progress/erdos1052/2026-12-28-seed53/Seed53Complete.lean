import Seed53Transfer

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000

variable {n : ℕ} {S : Finset ℕ}

/-- The uniform lower bound on the odd cost of the binary source forest. -/
theorem scl_thirteen (D : Data n S) (large : 17 ≤ padicValNat 2 n) :
    13 ≤ oddCost S (sourceForest n S 2) := by
  have lower := edw_complete D large
  have skip := scl_complete D large
  omega

/-- At equality only support 53 can occur. The exponent of eleven
is either two or a multiple of four. -/
theorem scl_equality (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13) :
    S = crlLabels 53 ∧ (n.factorization 11 = 2 ∨ 4 ∣ n.factorization 11) := by
  have shape : S = crlLabels 53 := by
    rcases D.shape with h|h
    · have bound := kyr_complete D large h
      omega
    exact h
  refine ⟨shape,?_⟩
  by_cases low : n.factorization 11 = 2
  · exact Or.inl low
  right
  by_contra miss
  have bound := haw_complete D large shape low miss
  omega

#print axioms scl_thirteen
#print axioms scl_equality

end FiveSeedForest
