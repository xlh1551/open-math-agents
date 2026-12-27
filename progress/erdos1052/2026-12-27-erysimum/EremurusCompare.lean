import EremurusTail

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 60000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

open ErmMode

variable {n : ℕ} {S W A : Finset ℕ} {m : ErmMode}

/-- In the low case 43 and 373 exhaust the two factors of 11.
Consequently the key of every actual ordinary prime is the prime itself. -/
theorem erm_key_eq (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (ha : ermLow m = true ↔ n.factorization 11 = 2)
    {q : ℕ} (qm : q ∈ clvU n S) : cwlKey (ermLow m) q = q := by
  unfold cwlKey
  split_ifs with h
  · exact ((eld_complete D large (ha.mp h.1) q qm h.2.2).resolve_left h.2.1).symm
  rfl

theorem erm_compare (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (e : S = ermLabels m) (ha : ermLow m = true ↔ n.factorization 11 = 2)
    (C : chrClosed n S W) (away : ermPair m = true → 31 ∉ W) :
    (∏ p ∈ ermPool m, ctiY false p) * (1-2*ermR m) ≤
      (∏ q ∈ arn_terminals W, ctiY false q) * (∏ p ∈ ermKeys m \ W, ctiY false p) := by
  let T := arn_terminals W
  let H := T.filter fun q => q ∈ ermPool m
  let R := T.filter fun q => q ∉ ermPool m
  let A := ermKeys m \ W
  have sub : H ∪ A ⊆ ermPool m := by
    intro q h
    rcases mem_union.mp h with h|h
    · exact (mem_filter.mp h).2
    exact (mem_sdiff.mp (mem_sdiff.mp h).1).1
  have dis : Disjoint H A := by
    apply disjoint_left.mpr
    intro q h a
    exact (mem_sdiff.mp a).2 (mem_filter.mp (mem_filter.mp h).1).1
  have listed : (∏ p ∈ ermPool m, ctiY false p) ≤
      (∏ q ∈ H, ctiY false q) * (∏ p ∈ A, ctiY false p) := by
    rw [← prod_union dis]
    exact prod_le_prod_of_subset_of_le_one sub
      (fun p h => (cti_y_pos false (erm_gt m p h)).le) (fun p _ _ => cti_y_le false p)
  have rs : R ⊆ arn_terminals W := filter_subset _ _
  have rest : 1-2*ermR m ≤ ∏ q ∈ R, ctiY false q := by
    apply erm_tail D e C away rs
    intro q h
    rw [erm_key_eq D large ha (C.1 (mem_filter.mp (rs h)).1)]
    exact (mem_filter.mp h).2
  have nn : 0 ≤ 1-2*ermR m := by cases m <;> decide +kernel
  have pos : 0 ≤ ∏ p ∈ ermPool m, ctiY false p :=
    prod_nonneg fun p h => (cti_y_pos false (erm_gt m p h)).le
  have hit := mul_le_mul listed rest nn (pos.trans listed)
  have split : (∏ q ∈ H, ctiY false q) * (∏ q ∈ R, ctiY false q) =
      ∏ q ∈ T, ctiY false q := prod_filter_mul_prod_filter_not T _ _
  rw [mul_right_comm (∏ q ∈ H, ctiY false q), split] at hit
  exact hit

theorem erm_terminal_bound (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (e : S = ermLabels m) (ha : ermLow m = true ↔ n.factorization 11 = 2)
    (C : chrClosed n S W) (away : ermPair m = true → 31 ∉ W)
    (upper : cinPair (ermPair m) * arnRatio W ≤ elcU (ermLow m)) :
    ermD m * arnRatio W ≤ (∏ q ∈ arn_terminals W, ctiY false q) *
      (∏ p ∈ ermKeys m \ W, ctiY false p) := by
  have cmp := erm_compare D large e ha C away
  have pos : 0 < cinPair (ermPair m) := by cases m <;> decide +kernel
  apply (mul_le_mul_iff_right₀ pos).mp
  rw [mul_left_comm]
  exact ((mul_le_mul_of_nonneg_left upper (by unfold ermD; positivity : 0 ≤ ermD m)).trans
    (erm_baseline m)).trans (mul_le_mul_of_nonneg_left cmp pos.le)

#print axioms erm_key_eq
#print axioms erm_compare
#print axioms erm_terminal_bound

end FiveSeedForest
