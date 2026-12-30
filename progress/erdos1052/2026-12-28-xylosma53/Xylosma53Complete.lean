import Xylosma53Test

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 20000

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

variable {n : ℕ} {S : Finset ℕ}

/-- The count on the binary side is at least forty-four, including
two and three. The outside contributes at least thirty-eight more. -/
theorem xyl_complete (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13) (at60 : kdnM n S = 60) :
    24 ≤ (anchorForest n S \ wmwKeys).card ∧
    44 ≤ (insert 2 (sourceForest n S 2)).card ∧ 82 ≤ n.primeFactors.card := by
  have more := (xnt_complete D large cost at60 xyl_test).1
  have even := (xyl_parity D large cost at60).2
  have binary := wmw_count D large cost at60
  have outside := (tgn_complete D large cost at60).1
  have five : S.card = 5 := by rw [(scl_equality D large cost).1]; decide
  have inc : kdnOutside n S false ⊆ crdOutside n S \ S := sdiff_subset
  have enough := outside.trans (card_le_card inc)
  have left : (crdOutside n S \ S).card + S.card = (crdOutside n S).card :=
    card_sdiff_add_card_eq_card (crd_cover D)
  have sub : sourceForest n S 2 ⊆ ordinary n S := filter_subset _ _
  have part : insert 2 (sourceForest n S 2) ⊆ n.primeFactors :=
    insert_subset (Nat.mem_primeFactors.mpr ⟨Nat.prime_two,
      two_dvd_of_isUnitaryPerfect D.perfect, D.perfect.2.ne'⟩)
      (fun _ m => (mem_filter.mp (sub m)).1)
  have total : (crdOutside n S).card + (insert 2 (sourceForest n S 2)).card =
      n.primeFactors.card := card_sdiff_add_card_eq_card part
  omega

theorem xyl_raise (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13)
    (small : (insert 2 (sourceForest n S 2)).card < 44 ∨ n.primeFactors.card < 82) :
    61 ≤ kdnM n S := by
  have lower := thl_complete D large cost
  by_contra! upper
  have bound := (xyl_complete D large cost (by omega)).2
  omega

#print axioms xyl_complete
#print axioms xyl_raise

end FiveSeedForest
