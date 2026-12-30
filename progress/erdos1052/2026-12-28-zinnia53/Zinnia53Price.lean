import Zinnia53Tail

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
set_option exponentiation.threshold 20000

variable {Y V : Finset ℕ} {L : ℕ}

/-- A vertex with cost c is priced at the c-th power of L/(L+1).
Take the loss at every candidate whose true ratio is lower. -/
def znnDiscount (L : ℕ) (V : Finset ℕ) : ℚ :=
  ∏ p ∈ V, min 1 (nrxPart p / nrxPart L ^ branchCost p)

theorem znn_price (pos : 0 < L) (sub : Y ⊆ V) :
    znnDiscount L V * nrxPart L ^ (∑ p ∈ Y, branchCost p) ≤ arnRatio Y := by
  let f := fun p => nrxPart p / nrxPart L ^ branchCost p
  have nn : ∀ q ∈ V, 0 ≤ f q := fun _ _ => by unfold f nrxPart; positivity
  have floor : znnDiscount L V ≤ ∏ q ∈ Y, f q := by
    simpa only [ixbFloor, toList_toFinset, znnDiscount, f] using
      ixb_floor (L := V.toList) (A := Y) (f := f) (by simpa using sub) (by simpa using nn)
  unfold f at floor
  rw [prod_div_distrib, prod_pow_eq_pow_sum] at floor
  exact (le_div_iff₀ (by unfold nrxPart; positivity)).mp floor

theorem znn_charge : (∑ p ∈ trfBase, branchCost p) = 17 := by
  decide +kernel

theorem znn_cap :
    (nrxU false tmxH50.1 / arnRatio trfBase).den * (2^23)^(37-23) ≤ 2^441 := by
  decide +kernel

theorem znn_gap :
    nrxU false tmxH50.1 * (1+1/2^500) <
      arnRatio trfBase * (znnDiscount 9600 trfNext * nrxPart 9600 ^ 14 *
        nrxPart (2^23) ^ 24) := by
  decide +kernel

/-- The price contradiction applies to all subsets of the thirteen
candidates and makes no assumption about their ordinary children. -/
theorem znn_reject (sub : Y ⊆ trfNext) (cost : (∑ p ∈ Y, branchCost p) ≤ 14)
    (price : arnRatio trfBase * arnRatio Y *
      (nrxPart 9600 ^ (14 - ∑ p ∈ Y, branchCost p) * nrxPart (2^23) ^ 24) ≤
      nrxU false tmxH50.1 * (1+1/2^500)) : False := by
  let c := ∑ p ∈ Y, branchCost p
  let r := nrxPart 9600
  let t := nrxPart (2^23)
  have eq : 14 = c + (14-c) := (Nat.add_sub_of_le cost).symm
  have base : 0 ≤ arnRatio trfBase := prod_nonneg fun _ _ => by positivity
  have nn : 0 ≤ r ^ (14-c) * t ^ 24 := by unfold r t nrxPart; positivity
  apply znn_gap.not_ge
  apply le_trans _ price
  calc
    _ = arnRatio trfBase * (znnDiscount 9600 trfNext * r ^ c) *
        (r ^ (14-c) * t ^ 24) := by
      change arnRatio trfBase * (znnDiscount 9600 trfNext * r ^ 14 * t ^ 24) = _
      rw [show r ^ 14 = r ^ c * r ^ (14-c) by rw [←pow_add, ←eq]]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (znn_price (by decide : 0 < 9600) sub) base) nn

#print axioms znn_price
#print axioms znn_charge
#print axioms znn_cap
#print axioms znn_gap
#print axioms znn_reject

end FiveSeedForest
