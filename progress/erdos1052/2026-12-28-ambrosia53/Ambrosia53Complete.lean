import Ambrosia53Supply

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 12000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 20000

variable {n p : ℕ} {S : Finset ℕ}

/-- Different indices, including indices from different bases, require
different roots above the new threshold. -/
theorem abx_count (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13) (at60 : kdnM n S = 60) :
    (acnPairs n S).card ≤ ((adoRoots n S).filter fun q => 2^107 < q).card := by
  choose! f mem big hit using fun z (zm : z ∈ acnPairs n S) => abx_supply D large cost at60 zm
  apply card_le_card_of_injOn f
  · exact fun z m => mem_filter.mpr ⟨mem z m,big z m⟩
  intro x xm y ym same
  have first := hit x xm
  rw [same] at first
  exact acn_unique D (mem_filter.mp (mem y ym)).1 xm ym first (hit y ym)

theorem abx_complete (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13) (at60 : kdnM n S = 60) :
    (∑ s ∈ S, ((n.factorization s).divMaxPow 2).divisors.card) ≤
      ((adoRoots n S).filter fun q => 2^107 < q).card := by
  apply le_trans _ (abx_count D large cost at60)
  rw [acnPairs, card_sigma]
  apply le_of_eq
  exact sum_congr rfl fun s sm => (acn_card (acn_base D sm).2).symm

/-- A single root at or below 2^107 forces a strict improvement in the
divisor-count bound. The root count itself can still be eighteen. -/
theorem abx_strict (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13) (at60 : kdnM n S = 60)
    (pm : p ∈ adoRoots n S) (small : p ≤ 2^107) :
    (∑ s ∈ S, ((n.factorization s).divMaxPow 2).divisors.card) ≤ 17 := by
  have sub : ((adoRoots n S).filter fun q => 2^107 < q) ⊆ (adoRoots n S).erase p := by
    intro q qm
    obtain ⟨m,gt⟩ := mem_filter.mp qm
    exact mem_erase.mpr ⟨(small.trans_lt gt).ne',m⟩
  have bound := (abx_complete D large cost at60).trans (card_le_card sub)
  have total : (adoRoots n S).card ≤ 18 := amr_roots D large cost at60
  have eq := card_erase_add_one pm
  omega

theorem abx_high (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13) (at60 : kdnM n S = 60)
    (many : 17 < ∑ s ∈ S, ((n.factorization s).divMaxPow 2).divisors.card)
    (pm : p ∈ adoRoots n S) : 2^107 < p :=
  lt_of_not_ge fun small => many.not_ge (abx_strict D large cost at60 pm small)

#print axioms abx_count
#print axioms abx_complete
#print axioms abx_strict
#print axioms abx_high

end FiveSeedForest
