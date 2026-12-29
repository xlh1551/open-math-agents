import Viola53Parents

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 20000

variable {n : ℕ} {S K U : Finset ℕ}

/-- Between two states with the same single residual label, the
difference forest has no residual charge. -/
theorem vla_difference (D : Data n S) (shape : S = crlLabels 53)
    (sub : K ⊆ U) (inside : U ⊆ anchorForest n S)
    (C : chrClosed n S U) (V : chrClosed n S (anchorForest n S \ K))
    (ku : ulmOne (lotChosen n S) K 17) (uu : ulmOne (lotChosen n S) U 17) :
    lotTail * urtP ((U ∩ lotChosen n S) \ (K ∩ lotChosen n S)) ≤ arnRatio (U \ K) := by
  have closed : chrClosed n S (U \ K) := by
    refine ⟨sdiff_subset.trans C.1, ?_⟩
    intro r rm q qm hit
    obtain ⟨ru, miss⟩ := mem_sdiff.mp rm
    have comp := V.2 r (mem_sdiff.mpr ⟨inside ru,miss⟩) q qm hit
    exact mem_sdiff.mpr ⟨C.2 r ru q qm hit, (mem_sdiff.mp comp).2⟩
  have price := tus_price D shape closed (sdiff_subset.trans inside)
  have free (s : ℕ) (sm : s ∈ crlLabels 53) : ulmRest (lotChosen n S) (U \ K) s = 0 := by
    have add := ulm_add sub (lotChosen n S) s
    rw [ku s sm, uu s sm] at add
    omega
  have debit : (∏ s ∈ crlLabels 53, llpRate s ^
      (charge (U \ K) s - charge ((U \ K) ∩ lotChosen n S) s)) = 1 := by
    apply prod_eq_one
    intro s sm
    rw [←ulm_rest (lotChosen n S) (U \ K) s, free s sm, zero_add, Nat.sub_self, pow_zero]
  have mask : (U \ K) ∩ lotChosen n S = (U ∩ lotChosen n S) \ (K ∩ lotChosen n S) := by
    ext p
    simp only [mem_sdiff, mem_inter]
    tauto
  unfold tusBound at price
  rw [debit, one_mul, mask] at price
  exact price

theorem vla_middle (D : Data n S) (shape : S = crlLabels 53)
    (sub : K ⊆ U) (inside : U ⊆ anchorForest n S)
    (C : chrClosed n S U) (V : chrClosed n S (anchorForest n S \ K))
    (ku : ulmOne (lotChosen n S) K 17) (uu : ulmOne (lotChosen n S) U 17)
    (first : K ∩ lotChosen n S = vlaB) (second : U ∩ lotChosen n S = vlaC)
    (low : vlaT vlaB 22 ≤ arnRatio K) (hi : arnRatio U ≤ vlaBeta * vlaT vlaC 38) : False := by
  have lower := vla_difference D shape sub inside C V ku uu
  rw [first, second] at lower
  apply vla_gaps.2.2.2.2.not_ge
  apply le_trans _ hi
  rw [←tus_ratio sub]
  exact mul_le_mul lower low (by decide +kernel) (prod_nonneg fun _ _ => by positivity)

#print axioms vla_difference
#print axioms vla_middle

end FiveSeedForest
