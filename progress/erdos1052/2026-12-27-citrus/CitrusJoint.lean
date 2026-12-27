import CitrusOverlap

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
theorem clk_baseline (D : Data n S) (ha : a = true ↔ ¬4 ∣ n.factorization 11) :
    citBase S ≤ (∏ q ∈ cedPaid n S, citB q) * (∏ q ∈ cisPaid n S a, citB q) := by
  let V := cedPaid n S ∪ cisPaid n S a
  have eligible (q : ℕ) (h : q ∈ V) : cisEligible S q := by
    rcases mem_union.mp h with left|right
    · exact cis_left D left
    exact cis_right D ha right
  calc
    _ ≤ ∏ q ∈ citZ S, citB q := cit_baseline D
    _ = ∏ q ∈ citZ S ∪ V, citB q := by
      apply prod_subset subset_union_left
      intro q qm miss
      have mem := (mem_union.mp qm).resolve_left miss
      exact cit_default ((cit_hit D (eligible q mem)).resolve_left miss)
    _ ≤ ∏ q ∈ V, citB q :=
      prod_le_prod_of_subset_of_le_one subset_union_right
        (fun q _ => (cit_unit q).1.le) (fun q _ _ => (cit_unit q).2)
    _ = _ := prod_union (cis_paid_disjoint n S a)

theorem clk_cost (D : Data n S) (ha : a = true ↔ ¬4 ∣ n.factorization 11) :
    citBase S * (∏ s ∈ S, clkFactor s (charge (sourceForest n S 2) s)) ≤ cisCost n S a := by
  have pos : 0 ≤ ∏ s ∈ S, clkFactor s (charge (sourceForest n S 2) s) :=
    prod_nonneg fun s sm => (clk_pos D sm _).le
  have base := clk_baseline D ha
  apply le_trans (mul_le_mul base (clk_paid D) pos ((cit_base_pos D).le.trans base))
  rw [mul_right_comm, ←prod_mul_distrib]
  exact mul_le_mul
    (prod_le_prod (fun q h => mul_nonneg (cit_unit q).1.le (clk_nonneg D h)) (fun q _ => clk_binary q))
    (prod_le_prod (fun q _ => (cit_unit q).1.le) (fun _ h => clk_outside D ha h))
    (prod_nonneg fun q _ => (cit_unit q).1.le)
    (prod_nonneg fun _ h => (chr_y_pos false (cis_left D h).1.one_lt).le)

/-- The only solution-dependent data left are the five charges, their
associated dyadic index and the single divisibility flag at 11. -/
theorem clk_complete (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 5)
    (ha : a = true ↔ ¬4 ∣ n.factorization 11) :
    let T := sourceForest n S 2
    let m := padicValNat 2 n+1-charge T 2
    cisBound a * (citBase S * (∏ s ∈ S, clkFactor s (charge T s))) ≤
      chrL true ^ m * cinU a :=
  (mul_le_mul_of_nonneg_left (clk_cost D ha) (cis_nonneg a)).trans
    (cis_complete D large cost ha)

#print axioms clk_baseline
#print axioms clk_cost
#print axioms clk_complete

end FiveSeedForest
