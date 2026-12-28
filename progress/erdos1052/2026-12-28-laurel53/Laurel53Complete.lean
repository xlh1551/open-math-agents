import Laurel53Price

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000

variable {n : ℕ} {S W V : Finset ℕ} {b : Bool}

theorem lrw_cancel (q : ℕ) :
    lrwW q * lrwBoost q = lrwRate^branchCost q * ((q:ℚ)/(q+1)) := by
  rw [lrwBoost, mul_div_cancel₀ _ (lrw_unit q).1.ne']

/-- Sum the costs over the entire forest, using each ordinary child at
most once. This form permits unit prices on all but 27 specified keys. -/
theorem lrw_product (D : Data n S) (shape : S = crlLabels 53) (C : chrClosed n S W) :
    (∏ q ∈ W, lrwLeft q) ≤ lrwRate^(∑ q ∈ W, branchCost q) * arnRatio W := by
  have cover : ∀ q ∈ W, q < 14000 → q ∈ lrsKeys :=
    fun _ h lt => lrs_cover D shape C h lt
  have ge (q : ℕ) (h : q ∈ W) := lrw_boost D C cover h
  have dis : Set.PairwiseDisjoint (↑W) (ordinaryChildren W) := by
    have sub : W ⊆ ordinary n S := fun _ h => mem_of_mem_erase (C.1 h)
    exact fun _ h _ k ne => ordinary_children_disjoint D sub h k ne
  have inside : W.biUnion (ordinaryChildren W) ⊆ W := by
    intro q h
    obtain ⟨_, _, qm⟩ := mem_biUnion.mp h
    exact (mem_filter.mp qm).1
  have boost : (∏ r ∈ W, ∏ q ∈ ordinaryChildren W r, lrwBoost q) ≤ ∏ q ∈ W, lrwBoost q := by
    rw [←prod_biUnion dis]
    exact prod_le_prod_of_subset_of_one_le inside
      (fun _ h => zero_le_one.trans (ge _ (inside h))) (fun _ h _ => ge _ h)
  calc
    _ ≤ ∏ r ∈ W, lrwW r * ∏ q ∈ ordinaryChildren W r, lrwBoost q :=
      prod_le_prod (fun q _ => (lrw_left q).1.le) (fun _ h => lrw_step D shape C cover h)
    _ ≤ (∏ r ∈ W, lrwW r) * (∏ q ∈ W, lrwBoost q) := by
      rw [prod_mul_distrib]
      exact mul_le_mul_of_nonneg_left boost (prod_nonneg fun q _ => (lrw_unit q).1.le)
    _ = ∏ q ∈ W, lrwRate^branchCost q * ((q:ℚ)/(q+1)) := by
      rw [←prod_mul_distrib]
      exact prod_congr rfl fun q _ => lrw_cancel q
    _ = _ := by unfold arnRatio; rw [prod_mul_distrib, prod_pow_eq_pow_sum]

/-- The low case deletes seven of the twenty-seven discounted terminals. -/
def lrwSet (b : Bool) : Finset ℕ := lrwD \ lvdSkip b

theorem lrw_size (b : Bool) : (lrwSet b).card = if b then 20 else 27 := by
  cases b <;> decide +kernel

theorem lrw_filter (D : Data n S) (shape : S = crlLabels 53) (C : chrClosed n S W) :
    (∏ q ∈ W.filter (fun q => q ∈ lrwD), lrwW q) ≤
      lrwRate^(∑ q ∈ W, branchCost q) * arnRatio W := by
  rw [prod_filter]
  exact lrw_product D shape C

/-- The outside test applies to the actual anchor terminals on any key
set containing 43 and 373. Keep their disjointness from the entire
outside set for reuse in ordered searches. -/
theorem lrw_complete (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (shape : S = crlLabels 53) (cost : oddCost S (sourceForest n S 2) ≤ 12)
    (ha : b = true ↔ n.factorization 11 = 2) (keys : {43,373} ⊆ V) :
    let T := sourceForest n S 2
    let m := kdnM n S
    let r := csmRatio m (aubOdd S T)
    let F := arn_terminals (anchorForest n S) ∩ V
    Disjoint F (kdnOutside n S b) ∧
    Disjoint (lvdSkip b) (anchorForest n S ∪ kdnOutside n S b) ∧
    (∀ s : ℕ, charge F s ≤ charge T s) ∧
    (b = true → charge F 11 = charge T 11) ∧
    arnRatio (anchorForest n S) ≤ r * (1+1/2^30) ∧
    lrwRate^(if b then 22 else 16) *
        (hthTail 11 23 * cinPair b * (r * ∏ q ∈ lrwSet b \ F, lrwW q)) ≤
      lrwRate^m * csmU b := by
  intro T m r F
  obtain ⟨sep, skip, pay, eq, bound, L, _, C, _, price⟩ :=
    lvd_complete D large shape cost ha keys
  exact ⟨sep, skip, pay, eq, bound, price lrwRate lrwD lrwW lrw_rate
    (fun q _ => ⟨(lrw_unit q).1.le, (lrw_unit q).2⟩) (lrw_filter D shape C)⟩

#print axioms lrw_cancel
#print axioms lrw_product
#print axioms lrw_size
#print axioms lrw_filter
#print axioms lrw_complete

end FiveSeedForest
