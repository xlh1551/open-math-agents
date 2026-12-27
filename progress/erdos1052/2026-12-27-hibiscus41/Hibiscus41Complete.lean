import Hibiscus41Price

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000

variable {n : ℕ} {S W L E : Finset ℕ}

theorem hbw_cancel (q : ℕ) :
    hbwW q * hbwBoost q = hbwRate^branchCost q * ((q:ℚ)/(q+1)) := by
  rw [hbwBoost, mul_div_cancel₀ _ (hbw_unit q).1.ne']

/-- Sum the costs over the entire forest, using each ordinary child at
most once. This form permits unit prices on all but 28 specified keys. -/
theorem hbw_product (D : Data n S) (shape : S = crlLabels 41) (C : chrClosed n S W)
    (cover : ∀ q ∈ W, q < 36000 → q ∈ hbsKeys) :
    (∏ q ∈ W, hbwLeft q) ≤ hbwRate^(∑ q ∈ W, branchCost q) * arnRatio W := by
  have ge (q : ℕ) (h : q ∈ W) := hbw_boost D C cover h
  have dis : Set.PairwiseDisjoint (↑W) (ordinaryChildren W) := by
    have sub : W ⊆ ordinary n S := fun _ h => mem_of_mem_erase (C.1 h)
    exact fun _ h _ k ne => ordinary_children_disjoint D sub h k ne
  have inside : W.biUnion (ordinaryChildren W) ⊆ W := by
    intro q h
    obtain ⟨_, _, qm⟩ := mem_biUnion.mp h
    exact (mem_filter.mp qm).1
  have boost : (∏ r ∈ W, ∏ q ∈ ordinaryChildren W r, hbwBoost q) ≤ ∏ q ∈ W, hbwBoost q := by
    rw [←prod_biUnion dis]
    exact prod_le_prod_of_subset_of_one_le inside
      (fun _ h => zero_le_one.trans (ge _ (inside h))) (fun _ h _ => ge _ h)
  calc
    _ ≤ ∏ r ∈ W, hbwW r * ∏ q ∈ ordinaryChildren W r, hbwBoost q :=
      prod_le_prod (fun q _ => (hbw_left q).1.le) (fun _ h => hbw_step D shape C cover h)
    _ ≤ (∏ r ∈ W, hbwW r) * (∏ q ∈ W, hbwBoost q) := by
      rw [prod_mul_distrib]
      exact mul_le_mul_of_nonneg_left boost (prod_nonneg fun q _ => (hbw_unit q).1.le)
    _ = ∏ q ∈ W, hbwRate^branchCost q * ((q:ℚ)/(q+1)) := by
      rw [←prod_mul_distrib]
      exact prod_congr rfl fun q _ => hbw_cancel q
    _ = _ := by unfold arnRatio; rw [prod_mul_distrib, prod_pow_eq_pow_sum]

theorem hbw_delete (dis : Disjoint E W) :
    (∏ q ∈ hbwD \ E, hbwW q) ≤ ∏ q ∈ W, hbwLeft q := by
  have sub : W.filter (fun q => q ∈ hbwD) ⊆ hbwD \ E := by
    intro q h
    obtain ⟨wm, dm⟩ := mem_filter.mp h
    exact mem_sdiff.mpr ⟨dm, fun em => disjoint_left.mp dis em wm⟩
  unfold hbwLeft
  rw [←prod_filter]
  exact prod_le_prod_of_subset_of_le_one sub (fun q _ => (hbw_unit q).1.le)
    (fun q _ _ => (hbw_unit q).2)

/-- Outside inequality at the fixed rate, after removing any collection
of keys disjoint from the selected outside forest. -/
theorem hbw_complete (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (shape : S = crlLabels 41) (sel : hthChosen n S 10 20 L)
    (dis : Disjoint E (csmW n S false L)) :
    let T := sourceForest n S 2
    let m := padicValNat 2 n+1-charge T 2
    let r := csmRatio m (aubOdd S T)
    hbwRate^15 * (hthTail 10 20 * (r * ∏ q ∈ hbwD \ E, hbwW q)) ≤
      hbwRate^m * csmU false :=
  hth_outside D large (hth_six D large shape) (by decide) (by decide) sel hbw_rate
    ((hbw_delete dis).trans (hbw_product D shape (hth_closed D sel)
      (hbs_coverage D shape sel)))

#print axioms hbw_cancel
#print axioms hbw_product
#print axioms hbw_delete
#print axioms hbw_complete

end FiveSeedForest
