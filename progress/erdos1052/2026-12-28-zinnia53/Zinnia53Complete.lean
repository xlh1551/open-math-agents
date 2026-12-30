import Zinnia53Price

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 12000000
set_option maxRecDepth 24000

variable {n R h k C : ℕ} {S : Finset ℕ}

/-- The first ten primes use seventeen units. The remaining cardinality
is odd, so at most thirty-seven primes remain. -/
theorem znn_room (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13) (at60 : kdnM n S = 60) :
    (kdnOutside n S false \ trfBase).card ≤ 37 := by
  have shape := (scl_equality D large cost).1
  have ha : false = true ↔ n.factorization 11 = 2 := by simp [trx_high D large cost at60]
  have hb := kdn_branch D large shape (cost.le.trans (by decide : 13 ≤ 22)) ha
  have base := trf_force D large cost at60
  have budget := kdn_budget D hb base
  rw [znn_charge, at60] at budget
  have size := card_sdiff_add_card_eq_card base
  rw [trf_size.1] at size
  have parity := tgn_parity D large cost at60
  omega

theorem znn_reserve (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13) (at60 : kdnM n S = 60)
    (high : 2^C < ∏ p ∈ S, (crdPower n p+1)) (rp : 0 < R)
    (cap : (nrxU false tmxH50.1 / arnRatio trfBase).den * R^(37-k) ≤ 2^h)
    (small : k ≤ 27) (fit : (h+5)*2^k ≤ C) :
    k < ((kdnOutside n S false \ trfBase).filter fun p => R ≤ p).card := by
  have shape := (scl_equality D large cost).1
  have ha : false = true ↔ n.factorization 11 = 2 := by simp [trx_high D large cost at60]
  have hb := kdn_branch D large shape (cost.le.trans (by decide : 13 ≤ 22)) ha
  rw [← tgn_target D large cost at60] at cap
  exact znn_large D large shape ha hb (trf_force D large cost at60)
    high (znn_room D large cost at60) rp cap small fit

/-- Twenty-four primes above this cutoff leave insufficient cost for the
ratio of the remaining primes, even at the lowest possible price. -/
theorem znn_few (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13) (at60 : kdnM n S = 60) :
    ((kdnOutside n S false \ trfBase).filter fun p => 2^23 ≤ p).card ≤ 23 := by
  let O := kdnOutside n S false
  let P := O \ trfBase
  let Y := nrxPrefix P 9600
  let Z := P \ Y
  let c := ∑ p ∈ Y, branchCost p
  have shape := (scl_equality D large cost).1
  have ha : false = true ↔ n.factorization 11 = 2 := by simp [trx_high D large cost at60]
  have hb := kdn_branch D large shape (cost.le.trans (by decide : 13 ≤ 22)) ha
  have base : trfBase ⊆ O := trf_force D large cost at60
  have ysub : Y ⊆ P := filter_subset _ _
  have dis : Disjoint trfBase Y := disjoint_left.mpr fun _ xm ym => (mem_sdiff.mp (ysub ym)).2 xm
  have inc : trfBase ∪ Y ⊆ O := union_subset base (ysub.trans sdiff_subset)
  have diff : kdnOutside n S false \ (trfBase ∪ Y) = Z := by
    ext p
    simp only [Z, P, O, mem_sdiff, mem_union]
    tauto
  have budget := kdn_budget D hb inc
  rw [sum_union dis, znn_charge, at60, diff] at budget
  have room : c + Z.card ≤ 38 := by unfold c; omega
  have count : Z.card ≤ 38-c := by omega
  by_contra! many
  have far : 23 < (Z.filter fun p => 2^23 ≤ p).card := by
    apply many.trans_le
    apply card_le_card
    intro p pm
    obtain ⟨member, big⟩ := mem_filter.mp pm
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨member, fun m =>
      (mem_filter.mp m).2.not_ge ((by decide : 9600 ≤ 2^23).trans big)⟩, big⟩
  obtain ⟨space, floor⟩ := kdn_floor count (nrx_lower P 9600) far
  have rem : 38-c-(23+1) = 14-c := by omega
  rw [rem] at floor
  have upper := (kdn_interval D large ha hb inc).2
  have split : arnRatio (trfBase ∪ Y) = arnRatio trfBase * arnRatio Y := prod_union dis
  rw [tgn_target D large cost at60, split, diff] at upper
  have nn : 0 ≤ arnRatio trfBase * arnRatio Y := by
    rw [←split]
    exact prod_nonneg fun _ _ => by positivity
  exact znn_reject (Y := Y) (trf_complete D large cost at60).2
    (show c ≤ 14 by omega) ((mul_le_mul_of_nonneg_left floor nn).trans upper)

theorem znn_complete (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13) (at60 : kdnM n S = 60) :
    (∏ p ∈ S, (crdPower n p+1)) ≤ 2^3741319168 := by
  by_contra! high
  exact (znn_few D large cost at60).not_gt
    (znn_reserve D large cost at60 high (by decide) znn_cap (by decide) (by decide))

theorem znn_raise (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13)
    (high : 2^3741319168 < ∏ p ∈ S, (crdPower n p+1)) : 61 ≤ kdnM n S := by
  have ne : kdnM n S ≠ 60 := fun at60 => high.not_ge (znn_complete D large cost at60)
  exact Nat.lt_of_le_of_ne (thl_complete D large cost) (Ne.symm ne)

#print axioms znn_room
#print axioms znn_reserve
#print axioms znn_few
#print axioms znn_complete
#print axioms znn_raise

end FiveSeedForest
