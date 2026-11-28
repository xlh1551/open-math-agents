import TensorSliceBlock
namespace TensorSliceBlock
open Matrix MvPolynomial

abbrev Sector (B C : Type) := (Fin 2 × Fin 2) ⊕ (Fin 2 × C) ⊕ (B × Fin 2)
abbrev Coord (B C : Type) := Fin 2 ⊕ B ⊕ Fin 2 ⊕ C
abbrev LocalCol (I B C : Type) := I ⊕ Fin 2 ⊕ Fin 2 ⊕ B ⊕ C
abbrev Col (A I B C O : Type) := (A × LocalCol I B C) ⊕ (O × (Fin 2 ⊕ Fin 2))

variable {A I B C O : Type}

def coords (P : I → Point B C) : I × Coord B C → ℂ :=
  fun ⟨i,j⟩ => j.elim (P i).Y (Sum.elim (P i).y (Sum.elim (P i).Z (P i).z))

def points (z : I × Coord B C → ℂ) : I → Point B C :=
  fun i => ⟨fun j => z (i,.inl j),fun j => z (i,.inr (.inl j)),
    fun k => z (i,.inr (.inr (.inl k))),fun k => z (i,.inr (.inr (.inr k)))⟩

def pack {K : Type} (U : A → I → K) (V W : A → Fin 2 → K) (v : A → B → K)
    (w : A → C → K) (S T : O → Fin 2 → K) : Col A I B C O → K :=
  Sum.elim (fun ⟨i,j⟩ => j.elim (U i) (Sum.elim (V i) (Sum.elim (W i) (Sum.elim (v i) (w i)))))
    (fun ⟨o,j⟩ => j.elim (S o) (T o))

noncomputable def mat [Fintype I] [Fintype O] {K : Type} [CommSemiring K]
    (f : ℂ →+* K) (z : I × Coord B C → K) (own : A → I) (D : O → Old A B C) :
    Matrix (A × Sector B C) (Col A I B C O) K := by
  classical
  let Y := fun (t : I) (j : Fin 2) => z (t,.inl j)
  let y := fun (t : I) (j : B) => z (t,.inr (.inl j))
  let Z := fun (t : I) (k : Fin 2) => z (t,.inr (.inr (.inl k)))
  let c := fun (t : I) (k : C) => z (t,.inr (.inr (.inr k)))
  exact fun ⟨i,row⟩ => match row with
    | .inl (j,k) =>
      (∑ t, Pi.single (.inl (i,.inl t)) (Y t j*Z t k)) +
      Pi.single (.inl (i,.inr (.inl j))) (Z (own i) k) +
      Pi.single (.inl (i,.inr (.inr (.inl k)))) (Y (own i) j)
    | .inr (.inl (j,k)) =>
      (∑ t, Pi.single (.inl (i,.inl t)) (Y t j*c t k)) +
      Pi.single (.inl (i,.inr (.inl j))) (c (own i) k) +
      Pi.single (.inl (i,.inr (.inr (.inr (.inr k))))) (Y (own i) j) +
      ∑ s, Pi.single (.inr (s,.inl j)) (f ((D s).x i*(D s).z k))
    | .inr (.inr (j,k)) =>
      (∑ t, Pi.single (.inl (i,.inl t)) (y t j*Z t k)) +
      Pi.single (.inl (i,.inr (.inr (.inr (.inl j))))) (Z (own i) k) +
      Pi.single (.inl (i,.inr (.inr (.inl k)))) (y (own i) j) +
      ∑ s, Pi.single (.inr (s,.inr k)) (f ((D s).x i*(D s).y j))

variable [Fintype A] [Fintype I] [Fintype B] [Fintype C] [Fintype O]

private theorem eval_single {J V : Type} [DecidableEq J] (z : V → ℂ) (j k : J) (a : MvPolynomial V ℂ) :
    eval z ((Pi.single j a : J → MvPolynomial V ℂ) k) = (Pi.single j (eval z a) : J → ℂ) k := by
  by_cases h : k=j
  · subst k; simp
  · simp [Pi.single_eq_of_ne h]

theorem specialized (own : A → I) (D : O → Old A B C) (z : I × Coord B C → ℂ) :
    (mat MvPolynomial.C X own D).map (eval z) = mat (RingHom.id ℂ) z own D := by
  classical
  apply Matrix.ext
  rintro ⟨i,row⟩ col
  change eval z (mat MvPolynomial.C X own D (i,row) col) = _
  rcases row with ⟨j,k⟩|⟨j,k⟩|⟨j,k⟩ <;>
    simp only [mat,Pi.add_apply,Finset.sum_apply,map_sum,map_add,eval_single,
      map_mul,eval_X,eval_C,RingHom.id_apply]

theorem hits_iff (own : A → I) (D : O → Old A B C) (P : I → Point B C) :
    Hits own P D ↔ Function.Surjective (mat (RingHom.id ℂ) (coords P) own D).mulVec := by
  classical
  constructor
  · intro hit h
    obtain ⟨U,V,W,v,w,S,T,h₁,h₂,h₃⟩ := hit (fun i j k => h (i,.inl (j,k)))
      (fun i j k => h (i,.inr (.inl (j,k)))) (fun i j k => h (i,.inr (.inr (j,k))))
    refine ⟨pack U V W v w S T,funext fun ⟨i,row⟩ => ?_⟩
    rcases row with ⟨j,k⟩|⟨j,k⟩|⟨j,k⟩
    all_goals simp only [Matrix.mulVec,mat,add_dotProduct,sum_dotProduct,single_dotProduct,
      pack,coords,Sum.elim_inl,Sum.elim_inr,RingHom.id_apply]
    · simpa only [mul_comm,mul_left_comm,mul_assoc] using (h₁ i j k).symm
    · simpa only [mul_comm,mul_left_comm,mul_assoc] using (h₂ i j k).symm
    · simpa only [mul_comm,mul_left_comm,mul_assoc] using (h₃ i j k).symm
  · intro onto K L R
    let target (x : A × Sector B C) : ℂ := match x with
      | (i,.inl (j,k)) => K i j k
      | (i,.inr (.inl (j,k))) => L i j k
      | (i,.inr (.inr (j,k))) => R i j k
    obtain ⟨f,hf⟩ := onto target
    refine ⟨fun i t => f (.inl (i,.inl t)),fun i j => f (.inl (i,.inr (.inl j))),
      fun i k => f (.inl (i,.inr (.inr (.inl k)))),fun i j => f (.inl (i,.inr (.inr (.inr (.inl j))))),
      fun i k => f (.inl (i,.inr (.inr (.inr (.inr k))))),fun s j => f (.inr (s,.inl j)),
      fun s k => f (.inr (s,.inr k)),?_,?_,?_⟩
    all_goals intro i j k
    · have := congrFun hf (i,.inl (j,k))
      simpa only [target,Matrix.mulVec,mat,coords,add_dotProduct,sum_dotProduct,single_dotProduct,Sum.elim_inl,Sum.elim_inr,RingHom.id_apply,
        mul_comm,mul_left_comm,mul_assoc] using this.symm
    · have := congrFun hf (i,.inr (.inl (j,k)))
      simpa only [target,Matrix.mulVec,mat,coords,add_dotProduct,sum_dotProduct,single_dotProduct,Sum.elim_inl,Sum.elim_inr,RingHom.id_apply,
        mul_comm,mul_left_comm,mul_assoc] using this.symm
    · have := congrFun hf (i,.inr (.inr (j,k)))
      simpa only [target,Matrix.mulVec,mat,coords,add_dotProduct,sum_dotProduct,single_dotProduct,Sum.elim_inl,Sum.elim_inr,RingHom.id_apply,
        mul_comm,mul_left_comm,mul_assoc] using this.symm

end TensorSliceBlock
#print axioms TensorSliceBlock.specialized
#print axioms TensorSliceBlock.hits_iff
