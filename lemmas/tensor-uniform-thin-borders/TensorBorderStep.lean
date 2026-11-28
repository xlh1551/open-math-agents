import TensorBorderPropagation
namespace TensorBorderPropagation
open CriticalTensor CriticalTensor.RectGrowth

/-- Make the fresh group the left summand and fold the earlier group into
the old axes. Bool labels true and false distinguish the two width-h groups. -/
private def mark {α β : Type} : β ⊕ (α ⊕ β) ≃ α ⊕ (Bool × β) where
  toFun
    | .inl j => .inr (true,j)
    | .inr (.inl i) => .inl i
    | .inr (.inr j) => .inr (false,j)
  invFun
    | .inl i => .inr (.inl i)
    | .inr (true,j) => .inl j
    | .inr (false,j) => .inr (.inr j)
  left_inv := by rintro (j|i|j) <;> rfl
  right_inv := by rintro (i|⟨b,j⟩); rfl; cases b <;> rfl

private def joinAxes (n h : ℕ) : Fin h ⊕ Fin (n+h) ≃ Fin n ⊕ (Bool × Fin h) :=
  ((Equiv.refl (Fin h)).sumCongr finSumFinEquiv.symm).trans mark

private theorem old_tail {p : Dimensions} {n : ℕ} (v : Fin p.base → Fin n → ℂ)
    (w : Bool → Fin p.extra → LocalAxis p n → ℂ) (t : Fin (p.base+p.extra)) (j : Fin p.h) :
    tail p v w (joinAxes p.base p.extra (.inr t)) (joinAxes n p.h (.inl j)) = 0 := by
  obtain ⟨s,rfl⟩ := finSumFinEquiv.surjective t
  cases s <;> simp [joinAxes,mark,tail]

/-- A width-h rectangular border and a full-rank crossing propagate to a new
border. No spanning hypothesis on the original central tensor is needed. -/
theorem border_step (p : Dimensions)
    (hr : RectBorder p.a p.d p.e p.h p.base p.extra) (hc : Cross p.a p.h p.extra) :
    RectBorder p.a (p.d+p.h) (p.e+p.h) p.h (p.base+p.extra) p.extra := by
  classical
  let F := joinAxes p.base p.extra
  let J := joinAxes p.d p.h
  let K := joinAxes p.e p.h
  obtain ⟨x,hx⟩ := relative_common p Bool hr hc
  let a := A p x
  let b := B p x
  let c := Cc p x
  have b0 (t : Fin (p.base+p.extra)) (j : Fin p.h) : b (F (.inr t)) (J (.inl j))=0 :=
    old_tail _ _ t j
  have c0 (t : Fin (p.base+p.extra)) (k : Fin p.h) : c (F (.inr t)) (K (.inl k))=0 :=
    old_tail _ _ t k
  refine ⟨fun t => a (F (.inl t)), fun t j => b (F (.inl t)) (J j), fun t k => c (F (.inl t)) (K k),
    fun t => a (F (.inr t)),fun t j => b (F (.inr t)) (J (.inr j)),
    fun t k => c (F (.inr t)) (K (.inr k)), ?_⟩
  intro T
  obtain ⟨z,hz⟩ := hx (fun r => T r.1 (J.symm r.2.1) (K.symm r.2.2))
  refine ⟨fun t i => z (F (.inl t),.inl i),fun t j => z (F (.inl t),.inr (.inl (J j))),
    fun t k => z (F (.inl t),.inr (.inr (K k))),
    fun t j => z (F (.inr t),.inr (.inl (J (.inl j)))),
    fun t k => z (F (.inr t),.inr (.inr (K (.inl k)))), ?_⟩
  intro i j k boundary
  have outside : (J j).isRight=true ∨ (K k).isRight=true := by
    rcases j with j|j <;> rcases k with k|k
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
    · simp at boundary
  let one (s : Pt p Bool) := z (s,.inl i)*(b s (J j)*c s (K k)) +
      a s i*(z (s,.inr (.inl (J j)))*c s (K k)) + a s i*(b s (J j)*z (s,.inr (.inr (K k))))
  have hit := (hz i (J j) (K k) outside).symm
  simp only [Equiv.symm_apply_apply] at hit
  rw [action] at hit
  change T i j k = ∑ s, one s at hit
  rw [hit,← F.sum_comp one,Fintype.sum_sum_type]
  apply congrArg₂ (·+·) rfl
  apply Finset.sum_congr rfl
  intro t _
  rcases j with j|j <;> rcases k with k|k <;>
    simp_all only [one,b0,c0,Sum.elim_inl,Sum.elim_inr,mul_zero,zero_mul,zero_add,add_zero,Sum.isLeft_inr,Bool.false_eq_true,or_self]

end TensorBorderPropagation
#print axioms TensorBorderPropagation.border_step
