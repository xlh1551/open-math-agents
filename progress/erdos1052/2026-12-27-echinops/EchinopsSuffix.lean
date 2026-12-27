import DryasComplete

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

/-- Each item records a candidate and the exact dyadic cost of its shift.
The suffix bound relaxes closure and allows every spare unit to be used by
a prime at the first cutoff. -/
def ecpSuffix : List (ℕ × ℕ) → ℕ → ℚ
  | [], d => (58000/58001)^d
  | (p,c) :: ps, d =>
    if c ≤ d then min (ecpSuffix ps d) ((p:ℚ)/(p+1) * ecpSuffix ps (d-c))
    else ecpSuffix ps d

theorem ecp_suffix (ps : List (ℕ × ℕ)) (X : Finset ℕ) (d : ℕ)
    (cover : ∀ p ∈ X, (p,branchCost p) ∈ ps)
    (budget : (∑ q ∈ X, branchCost q) ≤ d) :
    ecpSuffix ps d ≤ arnRatio X * (58000/58001)^(d - ∑ q ∈ X, branchCost q) := by
  induction ps generalizing X d with
  | nil =>
    have empty : X = ∅ := eq_empty_of_forall_notMem fun p pm => List.not_mem_nil (cover p pm)
    simp [empty, ecpSuffix, arnRatio]
  | cons a ps ih =>
    obtain ⟨p,c⟩ := a
    rw [ecpSuffix]
    by_cases hit : p ∈ X ∧ branchCost p = c
    · obtain ⟨pm, rfl⟩ := hit
      have tail : ∀ q ∈ X.erase p, (q,branchCost q) ∈ ps := by
        intro q qm
        obtain ⟨ne, member⟩ := mem_erase.mp qm
        exact (List.mem_cons.mp (cover q member)).resolve_left (fun h => ne (congrArg Prod.fst h))
      have cost := add_sum_erase X branchCost pm
      have le : branchCost p ≤ d := by omega
      rw [if_pos le]
      apply le_trans (min_le_right _ _)
      have rem := ih (X.erase p) (d - branchCost p) tail (by omega)
      apply le_trans (mul_le_mul_of_nonneg_left rem (by positivity : 0 ≤ (p:ℚ)/(p+1)))
      rw [← mul_assoc, show d - branchCost p - ∑ q ∈ X.erase p, branchCost q =
          d - ∑ q ∈ X, branchCost q by omega]
      unfold arnRatio
      rw [mul_prod_erase X (fun r : ℕ => (r:ℚ)/(r+1)) pm]
    have tail : ∀ q ∈ X, (q,branchCost q) ∈ ps := by
      intro q qm
      rcases List.mem_cons.mp (cover q qm) with h|h
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
        exact (hit ⟨qm,rfl⟩).elim
      exact h
    have recu := ih X d tail budget
    split
    · exact le_trans (min_le_left _ _) recu
    exact recu

/-- The two prefix checks apply even when later choices are constrained
by closure and by earlier uses of the children. -/
theorem ecp_prune (ps : List (ℕ × ℕ)) (Y X : Finset ℕ) (d : ℕ) (U : ℚ)
    (dis : Disjoint Y X) (cover : ∀ p ∈ X, (p,branchCost p) ∈ ps)
    (budget : (∑ p ∈ X, branchCost p) ≤ d)
    (lo : U < arnRatio (Y ∪ X))
    (hi : arnRatio (Y ∪ X) * (58000/58001)^(d - (∑ p ∈ X, branchCost p) + 9) ≤
      U * (1 + 1/2^500)) :
    U < arnRatio Y ∧ arnRatio Y * ecpSuffix ps d * (58000/58001)^9 ≤ U * (1 + 1/2^500) := by
  have nn : 0 ≤ arnRatio Y := prod_nonneg fun _ _ => by positivity
  have mul : arnRatio (Y ∪ X) = arnRatio Y * arnRatio X := prod_union dis
  rw [mul] at lo hi
  refine ⟨lt_of_lt_of_le lo (mul_le_of_le_one_right nn (arn_upper X)), ?_⟩
  have bound := mul_le_mul_of_nonneg_left (ecp_suffix ps X d cover budget) nn
  rw [← mul_assoc] at bound
  rw [pow_add, ← mul_assoc] at hi
  exact (mul_le_mul_of_nonneg_right bound (by norm_num : (0:ℚ) ≤ (58000/58001)^9)).trans hi

#print axioms ecp_suffix
#print axioms ecp_prune

end FiveSeedForest
