import TensorFixedSliceTail

namespace TensorFixedSlice
open CriticalTensor

private theorem round_step {N NN D DD L n E : ℕ} (hd : 0<D) (den : DD=D+4)
    (base : 4*N=D*L+E) (step : NN=N+n*DD+L) :
    NN ⌈/⌉ DD ≤ N ⌈/⌉ D+n := by
  let q := N ⌈/⌉ D
  have capacity : N≤D*q := (ceilDiv_le_iff_le_mul hd).mp (le_refl q)
  have Lbound : D*L≤D*(4*q) := calc
    D*L ≤ 4*N := by omega
    _ ≤ 4*(D*q) := Nat.mul_le_mul_left 4 capacity
    _ = D*(4*q) := by ring
  have rounded : L≤4*q := by simpa [hd] using Lbound
  apply (ceilDiv_le_iff_le_mul (by omega : 0<DD)).mpr
  change NN≤DD*(q+n)
  calc
    NN = N+n*DD+L := step
    _ ≤ D*q+n*DD+4*q := by omega
    _ = DD*(q+n) := by rw [den]; ring

theorem step_le (a m : ℕ) (hm : a≤m) :
    expected (a+3) (m+2) ≤ expected (a+3) m+(a+3) := by
  obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le hm
  unfold expected
  rw [show 2*(a+v)+(a+3)-1=3*a+2*v+2 by omega,
      show 2*(a+v+2)+(a+3)-1=(3*a+2*v+2)+4 by omega]
  apply round_step (L:=(a+3)*(a+2*v)) (E:=a*(a+2)*(a+3)) (by omega) rfl <;> ring

/-- A new base case is needed only at the first two sizes and wherever the
required number of points rises by strictly less than the width-two growth cost. -/
def Anchor (a m : ℕ) : Prop :=
  m=a+3 ∨ m=a+4 ∨ ∃ p, a+3≤p ∧ m=p+2 ∧
    expected (a+3) m < expected (a+3) p+(a+3)

theorem anchor_cutoff (a K m : ℕ) (base : a+3≤K)
    (cut : a*(a+2)*(a+3) ≤ 2*K+(a+3)-1) (h : Anchor a m) : m≤K+1 := by
  rcases h with h|h|⟨p,hp,rfl,drop⟩
  · omega
  · omega
  · by_contra! above
    have eq := tail_count a p 1 (by omega) (by omega)
    simp only [Nat.mul_one] at eq
    omega

theorem last_anchor (a m : ℕ) (hm : a+3≤m) :
    ∃ b t, Anchor a b ∧ m=b+2*t ∧ expected (a+3) m=expected (a+3) b+(a+3)*t := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases anchor : Anchor a m
    · exact ⟨m,0,anchor,by simp,by simp⟩
    · have first : m≠a+3 := fun e => anchor (Or.inl e)
      have second : m≠a+4 := fun e => anchor (Or.inr (Or.inl e))
      let p := m-2
      have emin : a+3≤p := by dsimp [p]; omega
      have eqm : m=p+2 := by dsimp [p]; omega
      have nodrop : ¬ expected (a+3) m < expected (a+3) p+(a+3) :=
        fun drop => anchor (Or.inr (Or.inr ⟨p,emin,eqm,drop⟩))
      have next := step_le a p (by omega)
      rw [← eqm] at next
      obtain ⟨b,t,hb,ep,ec⟩ := ih p (by omega) emin
      refine ⟨b,t+1,hb,by omega,?_⟩
      rw [Nat.mul_add,Nat.mul_one]
      omega

/-- The number of certificates for any fixed first dimension is finite by
anchor_cutoff. One seed plus one border per anchor suffices for every larger size. -/
theorem of_anchors (a : ℕ) (cert : ∀ b, Anchor a b →
    Spans (a+3) b (b+1) (expected (a+3) b) ∧
    RectBorder (a+3) b (b+1) 2 (expected (a+3) b) (a+3))
    (m : ℕ) (hm : a+3≤m) : Spans (a+3) m (m+1) (expected (a+3) m) := by
  obtain ⟨b,t,hb,em,er⟩ := last_anchor a m hm
  obtain ⟨seed,border⟩ := cert b hb
  have sp := grow_rect (a+3) b (b+1) 2 (expected (a+3) b) (a+3) t seed border
    (cross_width_two (a+3) (by omega))
  rw [er,em,show b+2*t+1=b+1+2*t by omega]
  exact sp

#print axioms step_le
#print axioms anchor_cutoff
#print axioms last_anchor
#print axioms of_anchors
end TensorFixedSlice
