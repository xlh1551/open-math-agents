import Angelica53Spare

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 20000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 20000

variable {n : ℕ} {S : Finset ℕ}

/-- Each index uses a root and a large ordinary prime. Four specified
indices force an additional place in one of those two counts. -/
theorem ang_double (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13) (at60 : kdnM n S = 60) :
    2*(acnPairs n S).card + 4 ≤ (adoRoots n S).card + (angHigh n S).card := by
  choose! f mem big hit using fun z (zm : z ∈ acnPairs n S) => abx_supply D large cost at60 zm
  have pick : angPick n S f := fun z zm => ⟨mem z zm, big z zm, hit z zm⟩
  have roots : (acnPairs n S).image f ⊆ adoRoots n S := by
    intro q qm
    obtain ⟨z,zm,rfl⟩ := mem_image.mp qm
    exact mem z zm
  have high : (acnPairs n S).image f ⊆ angHigh n S := by
    intro q qm
    obtain ⟨z,zm,rfl⟩ := mem_image.mp qm
    exact mem_filter.mpr ⟨ang_out D large cost at60 pick zm, (big z zm).le⟩
  have size : ((acnPairs n S).image f).card = (acnPairs n S).card := by
    apply card_image_of_injOn
    intro z zm u um same
    exact ang_distinct D pick zm um same
  have room := ang_spare D large cost at60 pick
  rw [angSpare, card_disjSum, card_sdiff_of_subset roots, card_sdiff_of_subset high] at room
  have left := card_le_card roots
  have right := card_le_card high
  omega

#print axioms ang_double

theorem ang_complete (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13) (at60 : kdnM n S = 60) :
    (∑ s ∈ S, ((n.factorization s).divMaxPow 2).divisors.card) ≤ 15 := by
  have left : (adoRoots n S).card ≤ 18 := amr_roots D large cost at60
  have right : (angHigh n S).card ≤ 17 := aem_large D large cost at60
  have bound := ang_double D large cost at60
  apply le_trans _ (show (acnPairs n S).card ≤ 15 by omega)
  rw [acnPairs, card_sigma]
  apply le_of_eq
  exact sum_congr rfl fun s sm => (acn_card (acn_base D sm).2).symm

#print axioms ang_complete

theorem ang_raise (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13)
    (many : 15 < ∑ s ∈ S, ((n.factorization s).divMaxPow 2).divisors.card) :
    61 ≤ kdnM n S := by
  have ne : kdnM n S ≠ 60 := fun at60 =>
    many.not_ge (ang_complete D large cost at60)
  exact Nat.lt_of_le_of_ne (thl_complete D large cost) (Ne.symm ne)

#print axioms ang_raise

end FiveSeedForest
