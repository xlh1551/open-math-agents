import TensorTernaryWords
import TensorPacked

namespace TensorTernary
open Function Matrix
open scoped BigOperators

def rowWord (a b c r : ℕ) (x y z : ℕ → ℕ → ℕ) (w : ℕ → Word)
    (i j k : ℕ) : Word :=
  total r fun t =>
    let off := t.val * (a+b+c)
    add (add (scale (y t j * z t k) (w (off+i)))
             (scale (x t i * z t k) (w (off+a+j))))
        (scale (x t i * y t j) (w (off+a+b+k)))

private def tangent {a b c r : ℕ} (x y z : ℕ → ℕ → ℕ) :
    Matrix (Fin a × Fin b × Fin c) (Fin r × (Fin a ⊕ Fin b ⊕ Fin c)) ℕ :=
  fun row col => match col.2 with
  | .inl i => if i=row.1 then y col.1 row.2.1 * z col.1 row.2.2 else 0
  | .inr (.inl j) => if j=row.2.1 then x col.1 row.1 * z col.1 row.2.2 else 0
  | .inr (.inr k) => if k=row.2.2 then x col.1 row.1 * y col.1 row.2.1 else 0

private def varIndex {a b c r : ℕ} (col : Fin r × (Fin a ⊕ Fin b ⊕ Fin c)) : ℕ :=
  let off := col.1.val*(a+b+c)
  match col.2 with
  | .inl i => off+i.val
  | .inr (.inl j) => off+a+j.val
  | .inr (.inr k) => off+a+b+k.val

private theorem row_injective (a b c : ℕ) :
    Injective (@TensorModularMinor.rowIndex a b c) := by
  rintro ⟨i,j,k⟩ ⟨i',j',k'⟩ h
  have pair := finProdFinEquiv.injective (Fin.ext h)
  have triple := finProdFinEquiv.injective (congrArg Prod.fst pair)
  have hi : i=i' := congrArg Prod.fst triple
  have hj : j=j' := congrArg Prod.snd triple
  have hk : k=k' := congrArg Prod.snd pair
  cases hi; cases hj; cases hk; rfl

/-- A packed ternary right inverse for the integer tangent matrix certifies that
the chosen points span every complex tensor of the given format. -/
theorem spans_of_words (a b c r : ℕ) (x y z : ℕ → ℕ → ℕ) (w : ℕ → Word)
    (cert : ∀ i : Fin a, ∀ j : Fin b, ∀ k : Fin c,
      rowWord a b c r x y z w i j k = (2^TensorModularMinor.rowIndex (i,j,k),0)) :
    ∃ X : Fin r → Fin a → ℂ, ∃ Y : Fin r → Fin b → ℂ, ∃ Z : Fin r → Fin c → ℂ,
      ∀ T : Fin a → Fin b → Fin c → ℂ, ∃ u : Fin r → Fin a → ℂ,
      ∃ v : Fin r → Fin b → ℂ, ∃ zz : Fin r → Fin c → ℂ, ∀ i j k,
      T i j k = ∑ t, (u t i*(Y t j*Z t k)+X t i*(v t j*Z t k)+X t i*(Y t j*zz t k)) := by
  classical
  let A := @tangent a b c r x y z
  have onto : Surjective (A.map (Nat.castRingHom ℂ)).mulVec := by
    apply TensorRadix.complex_of_modular_inverse 3 A
    let B : Matrix (Fin r × (Fin a ⊕ Fin b ⊕ Fin c)) (Fin a × Fin b × Fin c) (ZMod 3) :=
      fun col target => digit (w (varIndex col)) (TensorModularMinor.rowIndex target)
    refine ⟨B,?_⟩
    ext ⟨i,j,k⟩ target
    have eq := congrArg (fun word => digit word (TensorModularMinor.rowIndex target)) (cert i j k)
    simp only [rowWord,digit_total,digit_add,digit_scale,unit_digit] at eq
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [(row_injective a b c).eq_iff] at eq
    refine Eq.trans ?_ eq
    simp only [Fintype.sum_prod_type,Fintype.sum_sum_type,A,B,tangent,varIndex,Matrix.map_apply,
      apply_ite, map_zero, ite_mul,zero_mul,Finset.sum_ite_eq', Finset.mem_univ,if_true,
      add_assoc]
    rfl
  refine ⟨(fun t i => (x t i : ℂ)),(fun t j => (y t j : ℂ)),(fun t k => (z t k : ℂ)),fun T => ?_⟩
  obtain ⟨g,hg⟩ := onto (fun row => T row.1 row.2.1 row.2.2)
  refine ⟨(fun t i => g (t,.inl i)),(fun t j => g (t,.inr (.inl j))),
    (fun t k => g (t,.inr (.inr k))),fun i j k => ?_⟩
  have h := congrFun hg (i,j,k)
  rw [← h]
  simp [A,Matrix.mulVec,dotProduct,Fintype.sum_prod_type,Fintype.sum_sum_type,
    tangent,Matrix.map_apply,apply_ite,Finset.sum_add_distrib,mul_comm,mul_assoc,add_assoc]

#print axioms spans_of_words
end TensorTernary
