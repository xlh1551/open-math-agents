import CornflowerOverlap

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
theorem cfz_baseline (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (ha : a = true ↔ n.factorization 11 = 2) :
    cfyBase S a ≤ (∏ q ∈ cedPaid n S, cfyB q) * (∏ q ∈ cflPaid n S a, cfyB q) := by
  let V := cedPaid n S ∪ cflPaid n S a
  have eligible (q : ℕ) (h : q ∈ V) : cisEligible S q := by
    rcases mem_union.mp h with left|right
    · exact cis_left D left
    exact cfl_right D ha right
  calc
    _ ≤ ∏ q ∈ cmyZ S a, cfyB q := cfy_baseline D a
    _ = ∏ q ∈ cmyZ S a ∪ V, cfyB q := by
      apply prod_subset subset_union_left
      intro q qm miss
      have mem := (mem_union.mp qm).resolve_left miss
      apply cfy_default
      apply (cit_hit D (eligible q mem)).resolve_left
      intro hit
      apply miss
      refine mem_filter.mpr ⟨hit, ?_⟩
      intro on
      apply cnf_omit11 D large ha on
      rcases mem_union.mp mem with left|right
      · exact mem_union.mpr (Or.inl (ctr_member left))
      exact mem_union.mpr (Or.inr (mem_filter.mp (mem_filter.mp right).1).1)
    _ ≤ ∏ q ∈ V, cfyB q :=
      prod_le_prod_of_subset_of_le_one subset_union_right
        (fun q _ => (cfy_unit q).1.le) (fun q _ _ => (cfy_unit q).2)
    _ = _ := prod_union (cfl_paid_disjoint n S a)

theorem cfz_cost (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (ha : a = true ↔ n.factorization 11 = 2) :
    cfyBase S a * (∏ s ∈ S, cfzFactor s (charge (sourceForest n S 2) s)) ≤ cflCost n S a := by
  have pos : 0 ≤ ∏ s ∈ S, cfzFactor s (charge (sourceForest n S 2) s) :=
    prod_nonneg fun s sm => (cfz_pos D sm _).le
  have base := cfz_baseline D large ha
  apply le_trans (mul_le_mul base (cfz_paid D) pos ((cfy_base_pos S a).le.trans base))
  rw [mul_right_comm, ←prod_mul_distrib]
  exact mul_le_mul
    (prod_le_prod (fun q h => mul_nonneg (cfy_unit q).1.le (cfz_nonneg D h)) (fun q _ => cfz_binary q))
    (prod_le_prod (fun q _ => (cfy_unit q).1.le) (fun _ h => cfz_outside D ha h))
    (prod_nonneg fun q _ => (cfy_unit q).1.le)
    (prod_nonneg fun _ h => (cdr_y_pos false (cis_left D h).1.one_lt).le)

/-- The only solution-dependent data left are the five charges, their
associated dyadic index and the single exponent flag at 11. -/
theorem cfz_complete (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) ≤ 8)
    (ha : a = true ↔ n.factorization 11 = 2) :
    let T := sourceForest n S 2
    let m := padicValNat 2 n+1-charge T 2
    cflBound a * (cfyBase S a * (∏ s ∈ S, cfzFactor s (charge T s))) ≤
      cdrL true ^ m * cinU a :=
  (mul_le_mul_of_nonneg_left (cfz_cost D large ha) (cfl_nonneg a)).trans
    (cfl_complete D large cost ha)

#print axioms cfz_baseline
#print axioms cfz_cost
#print axioms cfz_complete

end FiveSeedForest
