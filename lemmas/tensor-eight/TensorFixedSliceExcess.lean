import TensorFixedSliceJump

namespace TensorFixedSlice
open CriticalTensor

/-- Extend the eventual affine count backwards along each parity class. -/
def baseline (a m : ℕ) : ℕ :=
  ((a+3)*(2*m-a)+(if a*(a+2)*(a+3)=0 then 0 else 1)) ⌈/⌉ 4

theorem baseline_le (a m : ℕ) (hm : a≤m) : baseline a m ≤ expected (a+3) m := by
  obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le hm
  let D := 3*a+2*v+2
  let N := (a+3)*(a+v)*(a+v+1)
  let L := (a+3)*(a+2*v)
  let E := a*(a+2)*(a+3)
  let q := N ⌈/⌉ D
  have hd : 0<D := by dsimp [D]; omega
  have cap : N≤D*q := (ceilDiv_le_iff_le_mul hd).mp (le_refl q)
  have factor : 4*N=D*L+E := by dsimp [N,D,L,E]; ring
  have bound : D*L+E≤D*(4*q) := calc
    D*L+E = 4*N := factor.symm
    _ ≤ 4*(D*q) := Nat.mul_le_mul_left 4 cap
    _ = D*(4*q) := by ring
  unfold baseline expected
  rw [show 2*(a+v)-a=a+2*v by omega,show 2*(a+v)+(a+3)-1=D by dsimp [D]; omega]
  change (L+(if E=0 then 0 else 1)) ⌈/⌉ 4 ≤ q
  apply (ceilDiv_le_iff_le_mul (by decide : 0<4)).mpr
  by_cases h : E=0
  · simpa [h,hd] using bound
  · simp only [if_neg h]
    by_contra! small
    have inv := Nat.mul_le_mul_left D (show 4*q≤L by omega)
    omega

theorem baseline_growth (a m t : ℕ) (hm : a≤m) :
    baseline a (m+2*t)=baseline a m+(a+3)*t := by
  unfold baseline
  rw [show 2*(m+2*t)-a=2*m-a+4*t by omega,Nat.mul_add,
    show (a+3)*(4*t)=4*((a+3)*t) by ring]
  simp only [Nat.ceilDiv_eq_add_pred_div]
  omega

/-- One seed and one border give a uniform additive upper bound on the whole
parity tail. Its overhead is computable at the seed. -/
theorem bounded_from_seed (a b t : ℕ) (hb : a≤b)
    (seed : Spans (a+3) b (b+1) (expected (a+3) b))
    (border : RectBorder (a+3) b (b+1) 2 (expected (a+3) b) (a+3)) :
    Spans (a+3) (b+2*t) (b+2*t+1)
      (expected (a+3) (b+2*t) + (expected (a+3) b - baseline a b)) := by
  have sp := grow_rect (a+3) b (b+1) 2 (expected (a+3) b) (a+3) t seed border
    (cross_width_two (a+3) (by omega))
  rw [show b+2*t+1=b+1+2*t by omega]
  apply TensorSixGrowth.spans_mono _ sp
  have h := baseline_le a (b+2*t) (by omega)
  rw [baseline_growth a b t hb] at h
  omega

/-- The bound on this construction's overhead becomes an equality once the
eventual count formula applies. -/
theorem eventual_excess (a b t : ℕ) (hb : a≤b)
    (cut : a*(a+2)*(a+3) ≤ 2*(b+2*t)+(a+3)-1) :
    expected (a+3) b+(a+3)*t =
    expected (a+3) (b+2*t)+(expected (a+3) b-baseline a b) := by
  have stable : expected (a+3) (b+2*t)=baseline a (b+2*t) :=
    eventual_formula a (b+2*t) (by omega) cut
  rw [stable,baseline_growth a b t hb]
  have := baseline_le a b hb
  omega

#print axioms bounded_from_seed
#print axioms eventual_excess
end TensorFixedSlice
