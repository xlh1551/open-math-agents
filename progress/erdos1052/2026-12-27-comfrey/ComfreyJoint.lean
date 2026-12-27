import ComfreyOverlap

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {n : ℕ} {S : Finset ℕ} {a : Bool}

/-- A single baseline for both sides. Adding unused small candidates can
only decrease the product. All remaining actual terminals have factor 1. -/
theorem cmz_baseline (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (ha : a = true ↔ n.factorization 11 = 2) :
    cmyBase a ≤ (∏ q ∈ cedPaid n S, cmyB q) * (∏ q ∈ cmfPaid n S a, cmyB q) := by
  let V := cedPaid n S ∪ cmfPaid n S a
  have eligible (q : ℕ) (h : q ∈ V) : cisEligible S q := by
    rcases mem_union.mp h with left|right
    · exact cis_left D left
    exact cmf_right D ha right
  calc
    _ ≤ ∏ q ∈ cmyZ S a, cmyB q := cmy_baseline D a
    _ = ∏ q ∈ cmyZ S a ∪ V, cmyB q := by
      apply prod_subset subset_union_left
      intro q qm miss
      have mem := (mem_union.mp qm).resolve_left miss
      apply cmy_default
      apply (cit_hit D (eligible q mem)).resolve_left
      intro hit
      apply miss
      refine mem_filter.mpr ⟨hit, ?_⟩
      intro on
      apply col_omit11 D large ha on
      rcases mem_union.mp mem with left|right
      · exact mem_union.mpr (Or.inl (ctr_member left))
      exact mem_union.mpr (Or.inr (mem_filter.mp (mem_filter.mp right).1).1)
    _ ≤ ∏ q ∈ V, cmyB q :=
      prod_le_prod_of_subset_of_le_one subset_union_right
        (fun q _ => (cmy_unit q).1.le) (fun q _ _ => (cmy_unit q).2)
    _ = _ := prod_union (cmf_paid_disjoint n S a)

theorem cmz_cost (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (ha : a = true ↔ n.factorization 11 = 2) :
    cmyBase a * (∏ s ∈ S, cmzFactor s (charge (sourceForest n S 2) s)) ≤ cmfCost n S a := by
  have pos : 0 ≤ ∏ s ∈ S, cmzFactor s (charge (sourceForest n S 2) s) :=
    prod_nonneg fun s sm => (cmz_pos D sm _).le
  have base := cmz_baseline D large ha
  apply le_trans (mul_le_mul base (cmz_paid D) pos ((cmy_base_pos a).le.trans base))
  rw [mul_right_comm, ←prod_mul_distrib]
  exact mul_le_mul
    (prod_le_prod (fun q h => mul_nonneg (cmy_unit q).1.le (cmz_nonneg D h)) (fun q _ => cmz_binary q))
    (prod_le_prod (fun q _ => (cmy_unit q).1.le) (fun _ h => cmz_outside D ha h))
    (prod_nonneg fun q _ => (cmy_unit q).1.le)
    (prod_nonneg fun _ h => (cmb_y_pos false (cis_left D h).1.one_lt).le)

/-- The only solution-dependent data left are the five charges, their
associated dyadic index and the single exponent flag at 11. -/
theorem cmz_complete (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) ≤ 7)
    (ha : a = true ↔ n.factorization 11 = 2) :
    let T := sourceForest n S 2
    let m := padicValNat 2 n+1-charge T 2
    cmfBound a * (cmyBase a * (∏ s ∈ S, cmzFactor s (charge T s))) ≤
      cmbL true ^ m * cinU a :=
  (mul_le_mul_of_nonneg_left (cmz_cost D large ha) (cmf_nonneg a)).trans
    (cmf_complete D large cost ha)

#print axioms cmz_baseline
#print axioms cmz_cost
#print axioms cmz_complete

end FiveSeedForest
