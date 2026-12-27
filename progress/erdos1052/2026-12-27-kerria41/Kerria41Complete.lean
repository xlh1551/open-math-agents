import Kerria41F

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 60000000
set_option maxRecDepth 16000

/-- Each block specifies an 11-charge and a closed interval of 17-charges.
The remaining three coordinates fill at most the residual budget. -/
def kyrBlocks : List (ℕ × ℕ × ℕ) := [
  (0,0,0), (0,1,1), (0,2,2), (0,3,3), (0,4,4), (0,5,6),
  (0,7,13), (1,0,0), (1,1,1), (1,2,2), (1,3,3), (1,4,4),
  (1,5,5), (1,6,12), (2,0,0), (2,1,1), (2,2,2), (2,3,4),
  (2,5,11), (3,0,1), (3,2,2), (3,3,5), (3,6,10), (4,0,2),
  (4,3,9), (5,0,8), (6,0,7), (7,0,6), (8,0,5), (9,0,4),
  (10,0,3), (11,0,2), (12,0,1), (13,0,0)]

theorem kyr_cover : jnpCover kyrBlocks := by decide +kernel

theorem kyr_tests : ∀ z ∈ kyrBlocks, jnpBatch z.1 z.2.1 z.2.2 = true := by
  simp only [kyrBlocks, List.forall_mem_cons]
  exact ⟨kyr_00, kyr_01, kyr_02, kyr_03, kyr_04, kyr_05,
      kyr_06, kyr_07, kyr_08, kyr_09, kyr_10, kyr_11,
      kyr_12, kyr_13, kyr_14, kyr_15, kyr_16, kyr_17,
      kyr_18, kyr_19, kyr_20, kyr_21, kyr_22, kyr_23,
      kyr_24, kyr_25, kyr_26, kyr_27, kyr_28, kyr_29,
      kyr_30, kyr_31, kyr_32, kyr_33, by simp⟩

theorem kyr_empty : ∀ v G, ¬ixbRoot v G :=
  jnp_empty kyrBlocks kyr_cover kyr_tests

/-- On support 41, the binary source forest requires at least 14 units
of odd cost whenever the dyadic valuation is at least 17. -/
theorem kyr_complete {n : ℕ} {S : Finset ℕ}
    (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (shape : S = crlLabels 41) :
    14 ≤ oddCost S (sourceForest n S 2) :=
  jnp_complete D large shape kyrBlocks kyr_cover kyr_tests

#print axioms kyr_cover
#print axioms kyr_tests
#print axioms kyr_empty
#print axioms kyr_complete

end FiveSeedForest
