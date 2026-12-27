import HawthornG

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 60000000
set_option maxRecDepth 16000

/-- Block coordinates are the 11-charge and inclusive bounds for the
17-charge. All three remaining charges range over the residual budget. -/
def hawBlocks : List (ℕ × ℕ × ℕ) := [
  (0,0,0), (0,1,1), (0,2,3), (0,4,6), (0,7,13), (0,14,22),
  (1,0,0), (1,1,2), (1,3,5), (1,6,12), (1,13,21), (2,0,1),
  (2,2,4), (2,5,11), (2,12,20), (3,0,1), (3,2,4), (3,5,19),
  (4,0,2), (4,3,9), (4,10,18), (5,0,2), (5,3,17), (6,0,4),
  (6,5,16), (7,0,6), (7,7,15), (8,0,14), (9,0,13), (10,0,12),
  (11,0,11), (12,0,10), (13,0,9), (14,0,8), (15,0,7), (16,0,6),
  (17,0,5), (18,0,4), (19,0,3), (20,0,2), (21,0,1), (22,0,0)]

theorem haw_cover : gypCover hawBlocks := by decide +kernel

theorem haw_tests : ∀ z ∈ hawBlocks, gypBatch z.1 z.2.1 z.2.2 = true := by
  simp only [hawBlocks, List.forall_mem_cons]
  exact ⟨haw_00, haw_01, haw_02, haw_03, haw_04, haw_05,
    haw_06, haw_07, haw_08, haw_09, haw_10, haw_11,
    haw_12, haw_13, haw_14, haw_15, haw_16, haw_17,
    haw_18, haw_19, haw_20, haw_21, haw_22, haw_23,
    haw_24, haw_25, haw_26, haw_27, haw_28, haw_29,
    haw_30, haw_31, haw_32, haw_33, haw_34, haw_35,
    haw_36, haw_37, haw_38, haw_39, haw_40, haw_41, by simp⟩

theorem haw_empty : ∀ v G, ¬gznRoot v G :=
  gyp_empty hawBlocks haw_cover haw_tests

/-- The support-53 middle branch requires at least 23 units of odd cost. -/
theorem haw_complete {n : ℕ} {S : Finset ℕ}
    (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (shape : S = crlLabels 53) (ne : n.factorization 11 ≠ 2) (bad : ¬4 ∣ n.factorization 11) :
    23 ≤ oddCost S (sourceForest n S 2) :=
  gyp_complete D large shape ne bad hawBlocks haw_cover haw_tests

#print axioms haw_cover
#print axioms haw_tests
#print axioms haw_empty
#print axioms haw_complete

end FiveSeedForest
