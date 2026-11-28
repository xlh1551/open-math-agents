import TensorRectGrowth

/-! Removing the original central block from the graded tangent argument.
The underlying matrix construction, polynomial intersection and graded
surjectivity lemmas are by @mattdorman (#13485). The relative theorem and
its application to smaller border certificates are by @xlh1551. -/
namespace TensorBorderPropagation
open CriticalTensor CriticalTensor.RectGrowth MvPolynomial

/-- A single parameter choice hits every prescribed entry outside the central
box, assuming only a border and a crossing certificate. -/
theorem relative_common (p : Dimensions) (G : Type) [Fintype G] [DecidableEq G]
    (hr : RectBorder p.a p.d p.e p.h p.base p.extra) (hc : Cross p.a p.h p.extra) :
    ∃ x : V p G → ℂ, ∀ T : RR p G → ℂ, ∃ z : CC p G → ℂ,
      ∀ i j k, (j.isRight=true ∨ k.isRight=true) →
        (actual p x).mulVec z (i,j,k) = T (i,j,k) := by
  classical
  let S := G ⊕ Pair G
  let M (s : S) := block p (MvPolynomial.X : V p G → MvPolynomial (V p G) ℂ) (.inr s)
  have openSet (s : S) : ∃ x : V p G → ℂ, Function.Surjective ((M s).map (eval x)).mulVec := by
    have each : ∃ x : V p G → ℂ, Function.Surjective (block p x (.inr s)).mulVec := by
      rcases s with g|q
      · exact border_rank p g hr
      · exact cross_rank p q hc
    obtain ⟨x,h⟩ := each
    exact ⟨x,by simpa only [M,block_eval] using h⟩
  obtain ⟨x,_,hx⟩ := simultaneous_surjectivity M openSet 1 one_ne_zero
  let I := Σ s : S, Row p (.inr s)
  let J := Σ s : S, Col p (.inr s)
  let rows (r : I) := row p (.inr r.1) r.2
  let cols (c : J) := col p (.inr c.1) c.2
  let N : Matrix I J ℂ := fun r c => tangent p x (rows r) (cols c)
  have onto : Function.Surjective N.mulVec := by
    apply graded_surjective (fun r => r.1) (fun c => c.1) (fun s => lev (.inr s)) N
    · rintro ⟨s,i⟩ ⟨t,j⟩ h hl
      exact off p x (.inr s) (.inr t) (fun eq => h (Sum.inr.inj eq)) hl i j
    · intro s
      apply cover_matrix _ (block p x (.inr s)) (fun i => ⟨⟨s,i⟩,rfl⟩) (fun j => ⟨⟨s,j⟩,rfl⟩)
      · rintro ⟨⟨t,i⟩,ht⟩
        change t=s at ht
        subst t
        exact ⟨i,rfl⟩
      · intro i j; rfl
      · simpa only [M,block_eval] using hx s
  let A : Matrix I (CC p G) ℂ := fun i j => tangent p x (rows i) j
  have hA : Function.Surjective A.mulVec := cover_matrix A N id cols Function.surjective_id (fun _ _ => rfl) onto
  refine ⟨x,fun T => ?_⟩
  obtain ⟨z,hz⟩ := hA (fun i => T (rows i))
  refine ⟨z,fun i j k h => ?_⟩
  obtain ⟨⟨s,r⟩,eq⟩ := row_surj p (i,j,k)
  cases s with
  | inl u =>
    obtain ⟨i',j',k'⟩ := r
    change (i',Sum.inl j',Sum.inl k') = (i,j,k) at eq
    cases eq
    simp at h
  | inr s =>
    have here := congrFun hz (⟨s,r⟩ : I)
    change (actual p x).mulVec z (row p (.inr s) r) = T (row p (.inr s) r) at here
    change row p (.inr s) r = (i,j,k) at eq
    rwa [eq] at here

end TensorBorderPropagation
#print axioms TensorBorderPropagation.relative_common
