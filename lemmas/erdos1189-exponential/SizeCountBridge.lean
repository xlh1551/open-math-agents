import CoverInterpolation
import Research.Basic

namespace Erdos1189.Enumeration

/-- The two definitions agree because admissibility passes to every subset. -/
theorem sfm_irreducible_iff (M : Finset ℕ) : SFM1189.Irreducible M ↔ IsIrreducibleCoveringSet M := by
  constructor
  · rintro ⟨⟨pos,cover⟩,minimal⟩
    exact ⟨⟨pos,cover⟩,fun N sub hN => minimal N sub hN.2⟩
  · rintro ⟨⟨pos,cover⟩,minimal⟩
    refine ⟨⟨pos,cover⟩,fun N sub hN => ?_⟩
    exact minimal N sub ⟨fun m hm => pos m (sub.le hm),hN⟩

theorem sfm_count_eq (k : ℕ) :
    Nat.card (SFM1189.IrreducibleOfSize k) = irreducibleCount k := by
  unfold irreducibleCount
  rw [← Nat.card_coe_set_eq]
  apply Nat.card_congr
  exact Equiv.subtypeEquivRight (fun M => and_congr_left' (sfm_irreducible_iff M))

#print axioms sfm_count_eq
end Erdos1189.Enumeration
