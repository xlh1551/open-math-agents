import TensorAnchorTotals

namespace TensorFixedSlice

/-- Reachability using exactly the regular width-two implication in H2. -/
inductive Reach (a : ℕ) (starts : ℕ → Prop) : ℕ → Prop
  | base {m : ℕ} : starts m → Reach a starts m
  | grow {m : ℕ} : a+3≤m → expected (a+3) (m+2)=expected (a+3) m+(a+3) →
      Reach a starts m → Reach a starts (m+2)

/-- Every anchor is indispensable for this propagation law, and together
they suffice. This is a statement about the rule, independent of how a
geometric witness at a starting size is found. -/
theorem reach_all_iff (a : ℕ) (starts : ℕ → Prop) :
    (∀ m, a+3≤m → Reach a starts m) ↔ (∀ m, Anchor a m → starts m) := by
  constructor
  · intro all m anchor
    have hm : a+3≤m := by
      rcases anchor with h|h|⟨p,hp,eq,_⟩ <;> omega
    cases all m hm with
    | base h => exact h
    | @grow p hp regular _ =>
      rcases anchor with first | second | ⟨q,_,eq,drop⟩
      · omega
      · omega
      · have same : p=q := by omega
        subst q
        omega
  · intro enough m hm
    induction m using Nat.strong_induction_on with
    | h m ih =>
      by_cases start : Anchor a m
      · exact Reach.base (enough m start)
      · let p := m-2
        have h₁ : m≠a+3 := fun e => start (Or.inl e)
        have h₂ : m≠a+4 := fun e => start (Or.inr (Or.inl e))
        have ep : m=p+2 := by dsimp [p]; omega
        have hp : a+3≤p := by dsimp [p]; omega
        have small := step_le a p (by omega)
        have noDrop : ¬ expected (a+3) m < expected (a+3) p+(a+3) :=
          fun drop => start (Or.inr (Or.inr ⟨p,hp,ep,drop⟩))
        have regular : expected (a+3) (p+2)=expected (a+3) p+(a+3) := by
          rw [ep] at noDrop
          omega
        exact ep ▸ Reach.grow hp regular (ih p (by omega) hp)

#print axioms reach_all_iff
end TensorFixedSlice
