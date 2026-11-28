import TensorBorderStep

namespace TensorBorderPropagation
open CriticalTensor RectGrowth

/-- Adding zero old points preserves a border certificate. -/
theorem border_mono {a b c h r s n : ℕ} (le : r≤n) (w : RectBorder a b c h r s) :
    RectBorder a b c h n s := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le le
  obtain ⟨X,Y,Z,x,y,z,hit⟩ := w
  let pad {q : ℕ} (f : Fin r → Fin q → ℂ) : Fin (r+d) → Fin q → ℂ :=
    Fin.addCases f (fun _ _ => 0)
  refine ⟨X,Y,Z,pad x,pad y,pad z,?_⟩
  intro T
  obtain ⟨U,V,W,v,w,eq⟩ := hit T
  refine ⟨U,V,W,pad v,pad w,?_⟩
  intro i j k hk
  rw [eq i j k hk,Fin.sum_univ_add]
  cases j <;> cases k <;> simp [pad]

theorem border_steps {a b c h r s : ℕ} (w : RectBorder a b c h r s)
    (cross : Cross a h s) (t : ℕ) : RectBorder a (b+h*t) (c+h*t) h (r+s*t) s := by
  induction t with
  | zero => simpa using w
  | succ t ih =>
    have next := border_step (⟨a,b+h*t,c+h*t,h,r+s*t,s⟩ : Dimensions) ih cross
    simpa only [Nat.mul_succ,Nat.add_assoc] using next

/-- Two small borders alone prove the registered six-slice propagation
implication. Neither small central box needs to span at its given count. -/
theorem six_propagation_of_small
    (even : RectBorder 6 2 3 2 2 6) (odd : RectBorder 6 3 4 2 5 6)
    {m r : ℕ} (hm : 2≤m) (hr : 3*m-4≤r) (seed : Spans 6 m (m+1) r) :
    Spans 6 (m+2) (m+2+1) (r+6) := by
  have cross := cross_width_two 6 (by decide)
  have border : RectBorder 6 m (m+1) 2 (3*m-4) 6 := by
    by_cases par : m%2=0
    · obtain ⟨t,rt⟩ : ∃ t, m=2+2*t := ⟨(m-2)/2,by omega⟩
      simpa only [← rt,show 3+2*t=m+1 by omega,show 2+6*t=3*m-4 by omega] using border_steps even cross t
    · obtain ⟨t,rt⟩ : ∃ t, m=3+2*t := ⟨(m-3)/2,by omega⟩
      simpa only [← rt,show 4+2*t=m+1 by omega,show 5+6*t=3*m-4 by omega] using border_steps odd cross t
  simpa only [Nat.mul_one,show m+1+2=m+2+1 by omega] using
    grow_rect 6 m (m+1) 2 r 6 1 seed (border_mono hr border) cross

end TensorBorderPropagation
#print axioms TensorBorderPropagation.border_mono
#print axioms TensorBorderPropagation.border_steps
#print axioms TensorBorderPropagation.six_propagation_of_small
