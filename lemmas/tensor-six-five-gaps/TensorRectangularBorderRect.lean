import TensorRectangularBorderGeometry
namespace TensorRectangularBorder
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

def idx (d m n i j k : ℕ) : Fin (nRows d m n) :=
  ⟨encode m n i j k % nRows d m n, Nat.mod_lt _ (by unfold nRows; positivity)⟩

theorem dot_append {J R : Type*} [Semiring R] (u v : List (J × ℕ)) (f : J → R) :
    sparseDot (u++v) f = sparseDot u f + sparseDot v f := by simp [sparseDot,List.sum_append]

theorem dot_flatten {J R : Type*} [Semiring R] (u : List (List (J × ℕ))) (f : J → R) :
    sparseDot u.flatten f = (u.map (fun l => sparseDot l f)).sum := by
  induction u with
  | nil => simp [sparseDot]
  | cons l u ih => simp [List.flatten_cons,dot_append,ih]

theorem dot_terms {R : Type*} [Semiring R] (D : Points) (d m n r i j k : ℕ) (f : Fin (nCols d m n r) → R) :
    sparseDot (terms D d m n r i j k) f =
      (∑ t : Fin (d+1), sparseDot (extraTerms D d m n r i j k t) f) +
      ∑ t : Fin r, ((oldTerm D d m n r i j k t).2:R)*f (oldTerm D d m n r i j k t).1 := by
  rw [terms,dot_append,dot_flatten]
  simp only [List.map_ofFn,List.sum_ofFn,Function.comp_apply,sparseDot]

theorem rect_of_onto (D : Points) (d m n r : ℕ)
    (index_ok : ∀ (i : Fin (d+1)) (j : Fin 2 ⊕ Fin m) (k : Fin 2 ⊕ Fin n),
      (j.isLeft=true ∨ k.isLeft=true) →
      decode m n (idx d m n i (tag j) (tag k)) = (i.val,tag j,tag k))
    (onto : Surjective ((mat D d m n r).map (Nat.castRingHom ℂ)).mulVec) :
    CriticalTensor.RectBorder (d+1) m n 2 r (d+1) := by
  refine ⟨fun t i => D.X t i,fun t j => D.Y t (tag j),fun t k => D.Z t (tag k),
    fun t i => D.x t i,fun t j => D.y t j,fun t k => D.z t k,?_⟩
  intro T
  let target (s : Fin (nRows d m n)) :=
    let q := decode m n s
    T ⟨q.1%(d+1),Nat.mod_lt _ (by omega)⟩ (untag m q.2.1) (untag n q.2.2)
  obtain ⟨f,hf⟩ := onto target
  refine ⟨(fun t i => f (column d m n r (t.val*pointWidth d m n+i))),
    (fun t j => f (column d m n r (t.val*pointWidth d m n+(d+1)+tag j))),
    (fun t k => f (column d m n r (t.val*pointWidth d m n+(d+1)+(m+2)+tag k))),
    (fun t j => f (column d m n r (baseOff d m n t+j))),
    (fun t k => f (column d m n r (baseOff d m n t+2+k))),?_⟩
  intro i j k hk
  let s := idx d m n i (tag j) (tag k)
  have dec : decode m n s = (i.val,tag j,tag k) := index_ok i j k hk
  have tar : target s = T i j k := by
    simp only [target,dec,untag_tag]
    congr 1; exact Fin.ext (Nat.mod_eq_of_lt i.isLt)
  have out := congrFun hf s
  change (∑ t, ((coeff (atRow D d m n r s) t : ℕ):ℂ)*f t) = target s at out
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
end TensorRectangularBorder
