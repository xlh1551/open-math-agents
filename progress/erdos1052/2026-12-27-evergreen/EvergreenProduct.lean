import EutremaComplete

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000

variable {n : ℕ} {S W : Finset ℕ} {a b w : ℕ → ℚ}

/-- All ordinary children of a nonterminal may contribute. Use the
disjointness of the child sets to spend each factor at most once. -/
theorem evg_product (D : Data n S) (C : chrClosed n S W)
    (wp : ∀ q ∈ W, 0 ≤ w q) (ap : ∀ q ∈ W, 0 ≤ a q) (bp : ∀ q ∈ W, 1 ≤ b q)
    (step : ∀ r ∈ W \ arn_terminals W,
      1 ≤ a r * w r * ∏ q ∈ ordinaryChildren W r, b q) :
    (∏ q ∈ arn_terminals W, w q) ≤
      (∏ r ∈ W \ arn_terminals W, a r) * ∏ q ∈ W, (w q * b q) := by
  let T := arn_terminals W
  let U := W \ T
  have inside : U ⊆ W := sdiff_subset
  have leaves : T ⊆ W := filter_subset _ _
  have dis : Set.PairwiseDisjoint (↑U) (ordinaryChildren W) := by
    have sub : W ⊆ ordinary n S := fun _ h => mem_of_mem_erase (C.1 h)
    exact fun _ h _ k ne => ordinary_children_disjoint D sub (inside h) (inside k) ne
  have cover : U.biUnion (ordinaryChildren W) ⊆ W := by
    intro q h
    obtain ⟨_, _, qm⟩ := mem_biUnion.mp h
    exact (mem_filter.mp qm).1
  have boost : (∏ r ∈ U, ∏ q ∈ ordinaryChildren W r, b q) ≤ ∏ q ∈ W, b q := by
    rw [←prod_biUnion dis]
    exact prod_le_prod_of_subset_of_one_le cover
      (fun _ h => zero_le_one.trans (bp _ (cover h))) (fun _ h _ => bp _ h)
  have pair : 1 ≤ (∏ r ∈ U, (a r * w r)) * ∏ q ∈ W, b q := by
    apply le_trans _ (mul_le_mul_of_nonneg_left boost
      (prod_nonneg fun r h => mul_nonneg (ap r (inside h)) (wp r (inside h))))
    rw [←prod_mul_distrib]
    exact one_le_prod step
  have split : (∏ r ∈ U, w r) * (∏ r ∈ T, w r) = ∏ r ∈ W, w r := prod_sdiff leaves
  calc
    _ ≤ ((∏ r ∈ U, (a r * w r)) * ∏ q ∈ W, b q) * ∏ q ∈ T, w q :=
      le_mul_of_one_le_left (prod_nonneg fun _ h => wp _ (leaves h)) pair
    _ = (∏ r ∈ U, a r) * ∏ q ∈ W, (w q * b q) := by
      rw [prod_mul_distrib, prod_mul_distrib, mul_right_comm _ (∏ q ∈ W, b q),
        mul_assoc (∏ r ∈ U, a r), split, mul_assoc]

/-- Apply all-child cancellation to a forest with a dyadic rate. The
nonterminal label factors remain available for a separate estimate. -/
theorem evg_weight {l : ℚ} (D : Data n S) (C : chrClosed n S W)
    (wp : ∀ q ∈ W, 0 ≤ w q) (ap : ∀ q ∈ W, 0 ≤ a q) (bp : ∀ q ∈ W, 1 ≤ b q)
    (cancel : ∀ q ∈ W, w q * b q = l^branchCost q * ((q:ℚ)/(q+1)))
    (step : ∀ r ∈ W \ arn_terminals W,
      1 ≤ a r * w r * ∏ q ∈ ordinaryChildren W r, b q) :
    (∏ q ∈ arn_terminals W, w q) ≤
      (∏ r ∈ W \ arn_terminals W, a r) * (l^(∑ q ∈ W, branchCost q) * arnRatio W) := by
  apply (evg_product D C wp ap bp step).trans
  have eq : (∏ q ∈ W, (w q * b q)) = ∏ q ∈ W, l^branchCost q * ((q:ℚ)/(q+1)) :=
    prod_congr rfl cancel
  rw [eq, prod_mul_distrib, prod_pow_eq_pow_sum, arnRatio]

#print axioms evg_product
#print axioms evg_weight

end FiveSeedForest
