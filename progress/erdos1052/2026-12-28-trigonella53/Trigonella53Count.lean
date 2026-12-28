import Trigonella53Gap

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 20000

variable {n : ℕ} {S : Finset ℕ}

theorem tgn_target (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13) (at60 : kdnM n S = 60) :
    kdnU n S false = nrxU false tmxH50.1 := by
  have shape := (scl_equality D large cost).1
  have vec : chvVector (sourceForest n S 2) 53 = tmxH50.1 :=
    ((trx_complete D large cost).2 at60).2.1
  unfold kdnU nrxU
  rw [←(mlw_index D shape).2.1, ←(mlw_index D shape).1, vec]

/-- With at most twenty-one vertices beyond the forced ten, at least
thirteen of these would have to be above the large cutoff. -/
theorem tgn_reserve (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13) (at60 : kdnM n S = 60)
    (few : (kdnOutside n S false \ trfBase).card ≤ 21) :
    let P := kdnOutside n S false \ trfBase
    12 < ((P \ nrxPrefix P 9600).filter fun p => 2^28 ≤ p).card := by
  intro P
  have shape := (scl_equality D large cost).1
  have ha : false = true ↔ n.factorization 11 = 2 := by simp [trx_high D large cost at60]
  have hb := kdn_branch D large shape (cost.le.trans (by decide : 13 ≤ 22)) ha
  have many := kdn_large (R := 2^28) (k := 12) (h := 377) D large shape ha hb
    (trf_force D large cost at60) few (by decide)
    (by rw [tgn_target D large cost at60]; exact tgn_cap) kdn_thresholds.2.1
  apply many.trans_le
  apply card_le_card
  intro p pm
  obtain ⟨member, big⟩ := mem_filter.mp pm
  exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨member, fun m =>
    (mem_filter.mp m).2.not_ge ((by decide : 9600 ≤ 2^28).trans big)⟩, big⟩

theorem tgn_outside (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13) (at60 : kdnM n S = 60) :
    32 ≤ (kdnOutside n S false).card := by
  let O := kdnOutside n S false
  let P := O \ trfBase
  let Y := nrxPrefix P 9600
  let Z := P \ Y
  have shape := (scl_equality D large cost).1
  have ha : false = true ↔ n.factorization 11 = 2 := by simp [trx_high D large cost at60]
  have hb := kdn_branch D large shape (cost.le.trans (by decide : 13 ≤ 22)) ha
  have base : trfBase ⊆ O := trf_force D large cost at60
  have total : P.card + trfBase.card = O.card := card_sdiff_add_card_eq_card base
  have ten := trf_size.1
  change 32 ≤ O.card
  by_contra! lt
  have few : P.card ≤ 21 := by omega
  have ysub : Y ⊆ P := filter_subset _ _
  have count : Z.card + Y.card = P.card := card_sdiff_add_card_eq_card ysub
  have size : Z.card ≤ 21-Y.card := by omega
  obtain ⟨space, floor⟩ := kdn_floor size (nrx_lower P 9600) (tgn_reserve D large cost at60 few)
  have dis : Disjoint trfBase Y := disjoint_left.mpr fun _ xm ym => (mem_sdiff.mp (ysub ym)).2 xm
  have inc : trfBase ∪ Y ⊆ O := union_subset base (ysub.trans sdiff_subset)
  obtain ⟨strict, upper⟩ := kdn_interval D large ha hb inc
  have diff : kdnOutside n S false \ (trfBase ∪ Y) = Z := by
    ext p
    simp only [Z, P, O, mem_sdiff, mem_union]
    tauto
  have split : arnRatio (trfBase ∪ Y) = arnRatio trfBase * arnRatio Y := prod_union dis
  have nonneg : 0 ≤ arnRatio trfBase * arnRatio Y := by
    rw [←split]
    exact prod_nonneg fun _ _ => by positivity
  rw [tgn_target D large cost at60, split] at strict upper
  rw [diff] at upper
  exact tgn_reject (Y := Y) (trf_complete D large cost at60).2 (by omega) strict
    ((mul_le_mul_of_nonneg_left floor nonneg).trans upper)

#print axioms tgn_target
#print axioms tgn_reserve
#print axioms tgn_outside

end FiveSeedForest
