import FleabanePrice

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000

variable {n : ℕ} {S W L E : Finset ℕ}

theorem flb_cancel (q : ℕ) :
    flbW q * flbBoost q = flbRate^branchCost q * ((q:ℚ)/(q+1)) := by
  rw [flbBoost, mul_div_cancel₀ _ (flb_unit q).1.ne']

/-- Sum the costs over the entire forest, using each ordinary child at
most once. This form permits unit prices on all but 44 specified keys. -/
theorem flb_product (D : Data n S) (shape : S = crlLabels 53) (C : chrClosed n S W)
    (cover : ∀ q ∈ W, q < 160000 → q ∈ flxKeys) :
    (∏ q ∈ W, flbLeft q) ≤ flbRate^(∑ q ∈ W, branchCost q) * arnRatio W := by
  have ge (q : ℕ) (h : q ∈ W) := flb_boost D C cover h
  have dis : Set.PairwiseDisjoint (↑W) (ordinaryChildren W) := by
    have sub : W ⊆ ordinary n S := fun _ h => mem_of_mem_erase (C.1 h)
    exact fun _ h _ k ne => ordinary_children_disjoint D sub h k ne
  have inside : W.biUnion (ordinaryChildren W) ⊆ W := by
    intro q h
    obtain ⟨_, _, qm⟩ := mem_biUnion.mp h
    exact (mem_filter.mp qm).1
  have boost : (∏ r ∈ W, ∏ q ∈ ordinaryChildren W r, flbBoost q) ≤ ∏ q ∈ W, flbBoost q := by
    rw [←prod_biUnion dis]
    exact prod_le_prod_of_subset_of_one_le inside
      (fun _ h => zero_le_one.trans (ge _ (inside h))) (fun _ h _ => ge _ h)
  calc
    _ ≤ ∏ r ∈ W, flbW r * ∏ q ∈ ordinaryChildren W r, flbBoost q :=
      prod_le_prod (fun q _ => (flb_left q).1.le) (fun _ h => flb_step D shape C cover h)
    _ ≤ (∏ r ∈ W, flbW r) * (∏ q ∈ W, flbBoost q) := by
      rw [prod_mul_distrib]
      exact mul_le_mul_of_nonneg_left boost (prod_nonneg fun q _ => (flb_unit q).1.le)
    _ = ∏ q ∈ W, flbRate^branchCost q * ((q:ℚ)/(q+1)) := by
      rw [←prod_mul_distrib]
      exact prod_congr rfl fun q _ => flb_cancel q
    _ = _ := by unfold arnRatio; rw [prod_mul_distrib, prod_pow_eq_pow_sum]

theorem flb_delete (dis : Disjoint E W) :
    (∏ q ∈ flbD \ E, flbW q) ≤ ∏ q ∈ W, flbLeft q := by
  have sub : W.filter (fun q => q ∈ flbD) ⊆ flbD \ E := by
    intro q h
    obtain ⟨wm, dm⟩ := mem_filter.mp h
    exact mem_sdiff.mpr ⟨dm, fun em => disjoint_left.mp dis em wm⟩
  unfold flbLeft
  rw [←prod_filter]
  exact prod_le_prod_of_subset_of_le_one sub (fun q _ => (flb_unit q).1.le)
    (fun q _ _ => (flb_unit q).2)

/-- Outside inequality at the fixed rate, after removing any collection
of keys disjoint from the selected outside forest. -/
theorem flb_complete (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (shape : S = crlLabels 53) (ne : n.factorization 11 ≠ 2) (miss : ¬4 ∣ n.factorization 11)
    (sel : eutChosen n S L) (dis : Disjoint E (csmW n S true L)) :
    let T := sourceForest n S 2
    let m := padicValNat 2 n+1-charge T 2
    let r := csmRatio m (aubOdd S T)
    flbRate^21 * (eutTail * cinPair true * (r * ∏ q ∈ flbD \ E, flbW q)) ≤
      flbRate^m * csmU false :=
  eut_outside D large ne miss sel flb_rate
    ((flb_delete dis).trans (flb_product D shape (eut_closed D miss sel)
      (flx_complete D shape miss sel)))

#print axioms flb_cancel
#print axioms flb_product
#print axioms flb_delete
#print axioms flb_complete

end FiveSeedForest
