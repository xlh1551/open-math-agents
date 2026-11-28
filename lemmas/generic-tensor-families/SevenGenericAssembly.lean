import SevenAllSizes
import TensorGenericDefinition

/-! Complex generic rank of the full seven-slice consecutive family.
The five finite anchors and borders are by @xlh1551. The dominance and
dimension-count arguments are those of the merged project reduction. -/
namespace TensorSevenGrowth
open Arxiv.«0805.3777» Set
open scoped Topology

theorem generic_rank_of_published_bounds
    (upperBound : ∀ {a b c r : ℕ}, CriticalTensor.Spans a b c r →
      ∃ U : Set (Holor ℂ [a,b,c]), IsOpen U ∧ Dense U ∧ ∀ T ∈ U, T.cprank ≤ r)
    (lowerBound : ∀ a b c r : ℕ, (a+b+c-2)*r < a*b*c →
      interior (closure {T : Holor ℂ [a,b,c] | T.cprank ≤ r}) = ∅)
    (m : ℕ) (hm : 7 ≤ m) :
    IsGenericRank [7,m,m+1] (7*m*(m+1) ⌈/⌉ (2*m+6)) := by
  let d := 2*m+6
  let r := 7*m*(m+1) ⌈/⌉ d
  have hd : 0 < d := by dsimp [d]; omega
  have hvol : 0 < 7*m*(m+1) := Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) (by omega)
  have hr : 0 < r := by
    by_contra! h
    have le := (ceilDiv_le_iff_le_mul hd).mp h
    rw [Nat.mul_zero] at le
    omega
  have dim : (7+m+(m+1)-2)*(r-1) < 7*m*(m+1) := by
    rw [show 7+m+(m+1)-2=d by dsimp [d]; omega]
    by_contra! le
    have bad : r ≤ r-1 := (ceilDiv_le_iff_le_mul hd).mpr le
    omega
  obtain ⟨U, hu, dense, upper⟩ := upperBound (all_sizes m hm)
  let K := closure {T : Holor ℂ [7,m,m+1] | T.cprank ≤ r-1}
  have lower : Dense Kᶜ := interior_eq_empty_iff_dense_compl.mp
    (lowerBound 7 m (m+1) (r-1) dim)
  refine ⟨U ∩ Kᶜ, hu.inter isClosed_closure.isOpen_compl, dense.inter_of_isOpen_left lower hu, ?_⟩
  intro T ht
  have hi : T.cprank ≤ r := upper T ht.1
  have lo : ¬ T.cprank ≤ r-1 := fun e => ht.2 (subset_closure e)
  change T.cprank=r
  omega

end TensorSevenGrowth
#print axioms TensorSevenGrowth.generic_rank_of_published_bounds
