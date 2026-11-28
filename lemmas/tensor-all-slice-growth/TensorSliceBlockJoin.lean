import TensorSliceBlockMatrix
namespace TensorSliceBlock
open Matrix MvPolynomial CriticalTensor.RectGrowth

private theorem coords_points {I B C : Type} (z : I × Coord B C → ℂ) : coords (points z) = z := by
  funext ⟨t,j⟩
  rcases j with j|j|j|j <;> rfl

private theorem open_hits {A I B C O : Type} [Fintype A] [Fintype I] [Fintype B] [Fintype C]
    [Fintype O] (own : A → I) (P : I → Point B C) (D : O → Old A B C) (hit : Hits own P D) :
    ∃ q : MvPolynomial (I × Coord B C) ℂ, q≠0 ∧
      ∀ z, eval z q≠0 → Hits own (points z) D := by
  classical
  have onto := (hits_iff own D P).mp hit
  rw [← specialized own D (coords P)] at onto
  obtain ⟨q,nq,hq⟩ := surjectivity_polynomial (mat MvPolynomial.C X own D) (coords P) onto
  refine ⟨q,nq,fun z hz => (hits_iff own D (points z)).mpr ?_⟩
  rw [coords_points,← specialized]
  exact hq z hz

/-- Independent local groups can share their new points. Their old points
are kept on their own slices. Polynomial nonvanishing produces one common
specialization of the new coordinates. -/
theorem join {A E I B C O F : Type} [Fintype A] [Fintype E] [Fintype I]
    [Fintype B] [Fintype C] [Fintype O] [Fintype F] (u : A → I) (v : E → I)
    (one : Feasible B C O u) (two : Feasible B C F v) :
    Feasible B C (O ⊕ F) (Sum.elim u v) := by
  classical
  obtain ⟨p,d,_,h⟩ := one
  obtain ⟨q,e,_,k⟩ := two
  obtain ⟨a,na,ha⟩ := open_hits u p d h
  obtain ⟨b,nb,hb⟩ := open_hits v q e k
  let guard : MvPolynomial (I × Coord B C) ℂ :=
    ∏ i : I, X (i,Sum.inl (0 : Fin 2)) * X (i,Sum.inr (Sum.inr (Sum.inl (0 : Fin 2))))
  have ng : guard ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => mul_ne_zero (X_ne_zero _) (X_ne_zero _)
  obtain ⟨z,g,ab⟩ := avoid_two ng (mul_ne_zero na nb)
  rw [map_mul] at ab
  have left := ha z (left_ne_zero_of_mul ab)
  have right := hb z (right_ne_zero_of_mul ab)
  have safe (i : I) : (points z i).Y 0 ≠ 0 ∧ (points z i).Z 0 ≠ 0 := by
    change eval z (∏ i : I, _) ≠ 0 at g
    rw [map_prod] at g
    have t := Finset.prod_ne_zero_iff.mp g i (Finset.mem_univ i)
    have non : z (i,.inl (0 : Fin 2)) * z (i,.inr (.inr (.inl (0 : Fin 2)))) ≠ 0 := by
      simpa only [map_mul,eval_X] using t
    exact mul_ne_zero_iff.mp non
  let d' : O ⊕ F → Old (A ⊕ E) B C := Sum.elim
    (fun s => ⟨Sum.elim (d s).x (fun _ => 0),(d s).y,(d s).z⟩)
    (fun s => ⟨Sum.elim (fun _ => 0) (e s).x,(e s).y,(e s).z⟩)
  refine ⟨points z,d',fun i => safe _,?_⟩
  intro K L R
  obtain ⟨U,V,W,v₁,w₁,S,T,h₁,h₂,h₃⟩ := left (fun i => K (.inl i)) (fun i => L (.inl i)) (fun i => R (.inl i))
  obtain ⟨U',V',W',v₂,w₂,S',T',k₁,k₂,k₃⟩ := right (fun i => K (.inr i)) (fun i => L (.inr i)) (fun i => R (.inr i))
  refine ⟨Sum.elim U U',Sum.elim V V',Sum.elim W W',Sum.elim v₁ v₂,Sum.elim w₁ w₂,
    Sum.elim S S',Sum.elim T T',?_,?_,?_⟩
  · rintro (i|i) j k
    · exact h₁ i j k
    · exact k₁ i j k
  · rintro (i|i) j k
    · simpa [d',Fintype.sum_sum_type] using h₂ i j k
    · simpa [d',Fintype.sum_sum_type] using k₂ i j k
  · rintro (i|i) j k
    · simpa [d',Fintype.sum_sum_type] using h₃ i j k
    · simpa [d',Fintype.sum_sum_type] using k₃ i j k
end TensorSliceBlock
#print axioms TensorSliceBlock.join
