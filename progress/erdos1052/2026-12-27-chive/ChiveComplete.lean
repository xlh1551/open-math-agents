import ChiveStart

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {n : ℕ} {S : Finset ℕ}

theorem chi_exclude (D : Data n S) (large : 17 ≤ padicValNat 2 n) :
    oddCost S (sourceForest n S 2) ≠ 4 := by
  intro cost
  let g := decide (7 ∈ crdOutside n S)
  let a := decide (¬4 ∣ n.factorization 11)
  let b := decide (¬8 ∣ n.factorization 17)
  have hg : g = true ↔ 7 ∈ crdOutside n S := decide_eq_true_iff
  have ha : a = true ↔ ¬4 ∣ n.factorization 11 := decide_eq_true_iff
  have hb : b = true ↔ ¬8 ∣ n.factorization 17 := decide_eq_true_iff
  have gb : b = true → g = true := fun e =>
    hg.mpr (chc_chain D (hb.mp e)).2.1
  have h31 : a = true → 31 ∈ crdOutside n S := fun e =>
    (ctn_chain D (ha.mp e)).2.2.1
  obtain ⟨t, ht, shape, pair⟩ := chv_complete D large cost hg.mp h31
  obtain ⟨x, y⟩ := chi_values D ha hb
  exact chi_start D cost shape ht hg ha hb (chi_table ht gb pair _ x _ y)

theorem chi_complete (D : Data n S) (large : 17 ≤ padicValNat 2 n) :
    5 ≤ oddCost S (sourceForest n S 2) := by
  have prior := ctl_complete D large
  have stricter := chi_exclude D large
  omega

#print axioms chi_exclude
#print axioms chi_complete

end FiveSeedForest
