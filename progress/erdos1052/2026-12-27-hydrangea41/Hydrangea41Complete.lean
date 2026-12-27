import Hydrangea41Tail

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000

variable {n : ℕ} {S : Finset ℕ}

theorem hyr_inside (n : ℕ) (S : Finset ℕ) :
    hyrChosen n S ⊆ anchorForest n S :=
  inter_subset_left.trans (filter_subset _ _)

theorem hyr_budget (n : ℕ) (S : Finset ℕ) (s : ℕ) :
    charge (hyrChosen n S) s ≤ charge (sourceForest n S 2) s := by
  rw [hlp_charge, hlp_charge]
  exact sum_le_sum_of_subset (fun _ h => mem_of_mem_erase (hyr_inside n S h))

theorem hyr_binary (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (shape : S = crlLabels 41) :
    let T := sourceForest n S 2
    let m := padicValNat 2 n+1-charge T 2
    let r := csmRatio m (aubOdd S T)
    let X := hyrChosen n S
    hyrTail * (∏ q ∈ X, hlbY q) ≤
      (∏ s ∈ crlLabels 41, hlpRate s ^ (charge T s - charge X s)) * (r * (1+1/2^30)) := by
  intro T m r X
  have sel : X ⊆ arn_terminals (anchorForest n S) := inter_subset_left
  have sub : anchorForest n S ⊆ T := fun _ h => mem_of_mem_erase h
  have nn : 0 ≤ ∏ q ∈ X, hlbY q := prod_nonneg fun _ h =>
    (hlb_y_pos (ced_spec D ((chr_anchor n S).1 (hyr_inside n S h))).1.one_lt).le
  rw [mul_comm hyrTail]
  apply le_trans (mul_le_mul_of_nonneg_left (hyr_tail D shape) nn)
  apply (hlp_complete D shape (chr_anchor n S) sub sel).trans
  exact mul_le_mul_of_nonneg_left (eut_binary D large).2
    (prod_nonneg fun s _ => pow_nonneg (zero_le_one.trans (hlp_rate s)) _)

/-- The same subset of 39 keys satisfies the outside and binary
comparisons, including the budget on every repeated label. -/
theorem hyr_complete (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (shape : S = crlLabels 41) (cost : oddCost S (sourceForest n S 2) ≤ 13) :
    let T := sourceForest n S 2
    let m := padicValNat 2 n+1-charge T 2
    let r := csmRatio m (aubOdd S T)
    ∃ X : Finset ℕ, X ⊆ hyrKeys ∧ (∀ s : ℕ, charge X s ≤ charge T s) ∧
      hbwRate^15 * (hthTail 10 20 * (r * ∏ q ∈ hbwD \ X, hbwW q)) ≤
        hbwRate^m * csmU false ∧
      hyrTail * (∏ q ∈ X, hlbY q) ≤
        (∏ s ∈ crlLabels 41, hlpRate s ^ (charge T s - charge X s)) * (r * (1+1/2^30)) := by
  intro T m r
  obtain ⟨L, sel⟩ := hth_select (hbe_complete D large shape cost)
  have dis : Disjoint (hyrChosen n S) (csmW n S false L) :=
    disjoint_left.mpr fun _ h => disjoint_left.mp (csm_disjoint n S false L) (hyr_inside n S h)
  exact ⟨hyrChosen n S, inter_subset_right, hyr_budget n S,
    hbw_complete D large shape sel dis, hyr_binary D large shape⟩

#print axioms hyr_inside
#print axioms hyr_budget
#print axioms hyr_binary
#print axioms hyr_complete

end FiveSeedForest
