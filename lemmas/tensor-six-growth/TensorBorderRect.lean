import TensorBorderGeometry
namespace TensorBorder
open Matrix Function
open scoped BigOperators

def tag {m : ℕ} : Fin 2 ⊕ Fin m → ℕ
  | .inl j => j.val
  | .inr j => 2+j.val

theorem tag_eq {m : ℕ} (j : Fin 2 ⊕ Fin m) :
    tag j = (finSumFinEquiv j : Fin (2+m)).val := by
  cases j <;> rfl

def untag (m j : ℕ) : Fin 2 ⊕ Fin m :=
  finSumFinEquiv.symm ⟨j%(2+m), Nat.mod_lt _ (by omega)⟩

@[simp] theorem untag_tag {m : ℕ} (j : Fin 2 ⊕ Fin m) : untag m (tag j) = j := by
  unfold untag
  rw [tag_eq]
  apply finSumFinEquiv.injective
  rw [Equiv.apply_symm_apply]
  exact Fin.ext (Nat.mod_eq_of_lt (finSumFinEquiv j).isLt)

def idx (m i j k : ℕ) : Fin (nRows m) :=
  ⟨encode m i j k % nRows m, Nat.mod_lt _ (by unfold nRows; omega)⟩

theorem dot_append {J R : Type*} [Semiring R] (u v : List (J × ℕ)) (f : J → R) :
    sparseDot (u++v) f = sparseDot u f + sparseDot v f := by simp [sparseDot,List.sum_append]

theorem dot_flatten {J R : Type*} [Semiring R] (u : List (List (J × ℕ))) (f : J → R) :
    sparseDot u.flatten f = (u.map (fun l => sparseDot l f)).sum := by
  induction u with
  | nil => simp [sparseDot]
  | cons l u ih => simp [List.flatten_cons,dot_append,ih]

theorem dot_terms {R : Type*} [Semiring R] (D : Points) (m r i j k : ℕ) (f : Fin (nCols m r) → R) :
    sparseDot (terms D m r i j k) f =
      (∑ t : Fin 6, sparseDot (extraTerms D m r i j k t) f) +
      ∑ t : Fin r, ((oldTerm D m r i j k t).2:R)*f (oldTerm D m r i j k t).1 := by
  rw [terms,dot_append,dot_flatten]
  simp only [List.map_ofFn,List.sum_ofFn,Function.comp_apply,sparseDot]

theorem rect_of_onto (D : Points) (m r : ℕ)
    (index_ok : ∀ (i : Fin 6) (j : Fin 2 ⊕ Fin m) (k : Fin 2 ⊕ Fin (m+1)),
      (j.isLeft=true ∨ k.isLeft=true) →
      decode m (idx m i (tag j) (tag k)) = (i.val,tag j,tag k))
    (onto : Surjective ((mat D m r).map (Nat.castRingHom ℂ)).mulVec) :
    CriticalTensor.RectBorder 6 m (m+1) 2 r 6 := by
  refine ⟨fun t i => D.X t i,fun t j => D.Y t (tag j),fun t k => D.Z t (tag k),
    fun t i => D.x t i,fun t j => D.y t j,fun t k => D.z t k,?_⟩
  intro T
  let target (s : Fin (nRows m)) :=
    let q := decode m s
    T ⟨q.1%6,Nat.mod_lt _ (by decide)⟩ (untag m q.2.1) (untag (m+1) q.2.2)
  obtain ⟨f,hf⟩ := onto target
  refine ⟨(fun t i => f (column m r (t.val*(2*m+11)+i))),
    (fun t j => f (column m r (t.val*(2*m+11)+6+tag j))),
    (fun t k => f (column m r (t.val*(2*m+11)+6+(m+2)+tag k))),
    (fun t j => f (column m r (baseOff m t+j))),
    (fun t k => f (column m r (baseOff m t+2+k))),?_⟩
  intro i j k hk
  let s := idx m i (tag j) (tag k)
  have dec : decode m s = (i.val,tag j,tag k) := index_ok i j k hk
  have tar : target s = T i j k := by
    simp only [target,dec,untag_tag]
    congr 1; exact Fin.ext (Nat.mod_eq_of_lt i.isLt)
  have out := congrFun hf s
  change (∑ t, ((coeff (atRow D m r s) t : ℕ):ℂ)*f t) = target s at out
  rw [sparse_eq,tar] at out
  rw [← out]
  unfold atRow
  rw [dec]
  simp only [dot_terms]
  congr 1
  · apply Finset.sum_congr rfl
    intro t _
    simp [sparseDot,extraTerms,Nat.cast_mul,mul_comm,mul_left_comm,mul_assoc,add_assoc]
  · apply Finset.sum_congr rfl
    intro t _
    cases j with
    | inl j =>
      cases k with
      | inl k => simp [oldTerm,tag,j.isLt,k.isLt,Nat.not_le_of_gt]
      | inr k => simp [oldTerm,tag,j.isLt,Nat.cast_mul,mul_comm,mul_left_comm,mul_assoc]
    | inr j =>
      cases k with
      | inl k =>
        have small : ¬ 2 ≤ k.val := by omega
        simp [oldTerm,tag,k.isLt,small,Nat.cast_mul,mul_comm,mul_left_comm,mul_assoc]
      | inr k => simp at hk
#print axioms rect_of_onto
end TensorBorder
