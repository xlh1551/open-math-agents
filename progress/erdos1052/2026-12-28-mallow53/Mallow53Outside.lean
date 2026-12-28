import Mallow53Data

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000

variable {b : Bool} {X G E : Finset ℕ} {v : ChvVector}

theorem mlw_weight_pos (A : Finset ℕ) : 0 < ∏ q ∈ A, lrwW q :=
  prod_pos (fun q _ => (lrw_unit q).1)

theorem mlw_out_pos (b : Bool) (v : ChvVector) (G : Finset ℕ) : 0 < mlwOutside b v G := by
  have r := fmt_ratio_pos v
  have den := mlw_weight_pos G
  have num := mlw_weight_pos (lrwSet b)
  have rate := zero_lt_one.trans_le lrw_rate
  have fixed : 0 < hthTail 11 23 * cinPair b := by cases b <;> norm_num [hthTail, cinPair]
  have cap : 0 < csmU b := by unfold csmU; positivity
  unfold mlwOutside
  positivity

/-- All selected keys outside the discount set have unit weight.
This identity moves their product to the denominator. -/
theorem mlw_discount (sub : X ⊆ lotAvail b) :
    (∏ q ∈ lrwSet b \ X, lrwW q) * (∏ q ∈ X, lrwW q) = ∏ q ∈ lrwSet b, lrwW q := by
  have eq : (lrwSet b ∪ X) \ X = lrwSet b \ X := by
    ext q
    simp only [mem_sdiff, mem_union]
    tauto
  rw [←eq, prod_sdiff (show X ⊆ lrwSet b ∪ X from subset_union_right)]
  symm
  apply prod_subset subset_union_left
  intro q qm out
  exact (mlw_keys b q (sub ((mem_union.mp qm).resolve_left out))).2 out

theorem mlw_outside (sub : X ⊆ lotAvail b) (split : X = G ∪ E) (dis : Disjoint G E)
    (bound : lrwRate^(if b then 22 else 16) *
      (hthTail 11 23 * cinPair b * (fmtRatio v * ∏ q ∈ lrwSet b \ X, lrwW q)) ≤
      lrwRate^fmtBits v * csmU b) :
    mlwOutside b v G * (∏ q ∈ E, 1/lrwW q) ≤ 1 := by
  have cap : 0 < csmU b := by unfold csmU; positivity
  have den := mul_pos (pow_pos (zero_lt_one.trans_le lrw_rate) (fmtBits v)) cap
  have step := mul_le_mul_of_nonneg_right bound (mlw_weight_pos X).le
  rw [mlwOutside, prod_div_distrib, prod_const_one, div_mul_div_comm, mul_one,
    div_le_one (mul_pos (mul_pos den (mlw_weight_pos G)) (mlw_weight_pos E)),
    ←mlw_discount sub]
  have join : (∏ q ∈ X, lrwW q) = (∏ q ∈ G, lrwW q) * (∏ q ∈ E, lrwW q) := by
    rw [split, prod_union dis]
  rw [mul_assoc (lrwRate^fmtBits v * csmU b), ←join]
  simpa only [mul_assoc] using step

#print axioms mlw_weight_pos
#print axioms mlw_out_pos
#print axioms mlw_discount
#print axioms mlw_outside

end FiveSeedForest
