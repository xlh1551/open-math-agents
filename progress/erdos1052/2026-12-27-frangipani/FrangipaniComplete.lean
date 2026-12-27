import FrangipaniTail

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000

variable {n : ℕ} {S : Finset ℕ}

theorem fgp_inside (n : ℕ) (S : Finset ℕ) :
    fgpChosen n S ⊆ anchorForest n S :=
  inter_subset_left.trans (filter_subset _ _)

theorem fgp_budget (n : ℕ) (S : Finset ℕ) (s : ℕ) :
    charge (fgpChosen n S) s ≤ charge (sourceForest n S 2) s := by
  rw [ffw_charge, ffw_charge]
  exact sum_le_sum_of_subset (fun _ h => mem_of_mem_erase (fgp_inside n S h))

theorem fgp_binary (j : EybMode) (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (shape : S = crlLabels 53) (bad : ¬4 ∣ n.factorization 11) :
    let T := sourceForest n S 2
    let m := padicValNat 2 n+1-charge T 2
    let r := csmRatio m (aubOdd S T)
    let X := fgpChosen n S
    fgpTail j * (∏ q ∈ X, eybY j q) ≤
      (∏ s ∈ crlLabels 53, ffwRate j s ^ (charge T s - charge X s)) * (r * (1+1/2^30)) := by
  intro T m r X
  have sel : X ⊆ arn_terminals (anchorForest n S) := inter_subset_left
  have sub : anchorForest n S ⊆ T := fun _ h => mem_of_mem_erase h
  have nn : 0 ≤ ∏ q ∈ X, eybY j q := prod_nonneg fun _ h =>
    (eyb_y_pos j (ced_spec D ((chr_anchor n S).1 (fgp_inside n S h))).1.one_lt).le
  rw [mul_comm (fgpTail j)]
  apply le_trans (mul_le_mul_of_nonneg_left (fgp_tail j D shape bad) nn)
  apply (ffw_complete j D shape (chr_anchor n S) sub sel).trans
  exact mul_le_mul_of_nonneg_left (eut_binary D large).2
    (prod_nonneg fun s _ => pow_nonneg (zero_le_one.trans (ffw_rate j s)) _)

/-- The same subset of 46 keys satisfies the outside and all three binary
comparisons, including the budget on every repeated label. -/
theorem fgp_complete (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (shape : S = crlLabels 53) (cost : oddCost S (sourceForest n S 2) ≤ 22)
    (ne : n.factorization 11 ≠ 2) (bad : ¬4 ∣ n.factorization 11) :
    let T := sourceForest n S 2
    let m := padicValNat 2 n+1-charge T 2
    let r := csmRatio m (aubOdd S T)
    ∃ X : Finset ℕ, X ⊆ fgpKeys ∧ (∀ s : ℕ, charge X s ≤ charge T s) ∧
      flbRate^21 * (eutTail * cinPair true * (r * ∏ q ∈ flbD \ X, flbW q)) ≤
        flbRate^m * csmU false ∧
      ∀ j : EybMode, fgpTail j * (∏ q ∈ X, eybY j q) ≤
        (∏ s ∈ crlLabels 53, ffwRate j s ^ (charge T s - charge X s)) * (r * (1+1/2^30)) := by
  intro T m r
  obtain ⟨L, sel⟩ := eut_select D large shape cost
  have dis : Disjoint (fgpChosen n S) (csmW n S true L) :=
    disjoint_left.mpr fun _ h => disjoint_left.mp (csm_disjoint n S true L) (fgp_inside n S h)
  exact ⟨fgpChosen n S, inter_subset_right, fgp_budget n S,
    flb_complete D large shape ne bad sel dis, fun j => fgp_binary j D large shape bad⟩

#print axioms fgp_inside
#print axioms fgp_budget
#print axioms fgp_binary
#print axioms fgp_complete

end FiveSeedForest
