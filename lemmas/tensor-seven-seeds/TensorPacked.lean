import TensorBinaryCheck
import Mathlib.Logic.Equiv.Fin.Basic

namespace TensorModularMinor
open Matrix Function Finset
open scoped BigOperators

/-- Index order is i-major, followed by j, followed by k. -/
def rowIndex {a b c : ℕ} (q : Fin a × Fin b × Fin c) : ℕ :=
  (finProdFinEquiv (finProdFinEquiv (q.1,q.2.1),q.2.2)).val

private theorem rowIndex_inj (a b c : ℕ) : Injective (@rowIndex a b c) := by
  rintro ⟨i,j,k⟩ ⟨i',j',k'⟩ h
  have pair := finProdFinEquiv.injective (Fin.ext h)
  have triple := finProdFinEquiv.injective (congrArg Prod.fst pair)
  have hi : i=i' := congrArg Prod.fst triple
  have hj : j=j' := congrArg Prod.snd triple
  have hk : k=k' := congrArg Prod.snd pair
  cases hi; cases hj; cases hk; rfl

def packedRow (a b c r : ℕ) (x y z W : Array ℕ) (i j k : ℕ) : ℕ :=
  xorRange r fun t =>
    let off := t.val*(a+b+c)
    let xi := (x[t.val]!).testBit i
    let yj := (y[t.val]!).testBit j
    let zk := (z[t.val]!).testBit k
    (if yj && zk then W[off+i]! else 0) ^^^
    (if xi && zk then W[off+a+j]! else 0) ^^^
    (if xi && yj then W[off+a+b+k]! else 0)

private def entry (x : Array ℕ) (t i : ℕ) : ℤ := if (x[t]!).testBit i then 1 else 0

private def varWord {a b c r : ℕ} (W : Array ℕ) (col : Fin r × (Fin a ⊕ Fin b ⊕ Fin c)) : ℕ :=
  let off := col.1.val*(a+b+c)
  match col.2 with
  | .inl i => W[off+i.val]!
  | .inr (.inl j) => W[off+a+j.val]!
  | .inr (.inr k) => W[off+a+b+k.val]!

/-- Verify a whole row of the rectangular right-inverse identity in one packed word. -/
theorem spans_of_packed (a b c r : ℕ) (x y z W : Array ℕ)
    (cert : ∀ i : Fin a, ∀ j : Fin b, ∀ k : Fin c,
      packedRow a b c r x y z W i j k = 2^(rowIndex (i,j,k))) :
    ∃ X : Fin r → Fin a → ℂ, ∃ Y : Fin r → Fin b → ℂ, ∃ Z : Fin r → Fin c → ℂ,
      ∀ T : Fin a → Fin b → Fin c → ℂ, ∃ u : Fin r → Fin a → ℂ,
      ∃ v : Fin r → Fin b → ℂ, ∃ w : Fin r → Fin c → ℂ, ∀ i j k, T i j k =
        ∑ t, (u t i*(Y t j*Z t k) + X t i*(v t j*Z t k) + X t i*(Y t j*w t k)) := by
  let X (t : Fin r) (i : Fin a) := entry x t i
  let Y (t : Fin r) (j : Fin b) := entry y t j
  let Z (t : Fin r) (k : Fin c) := entry z t k
  let A := tangentMatrix X Y Z
  have onto := surjective_of_packed_inverse A (varWord W) rowIndex (rowIndex_inj a b c)
  have h : Surjective (A.map (Int.castRingHom ℂ)).mulVec := by
    apply onto
    rintro ⟨i,j,k⟩ out
    rw [← cert i j k]
    unfold packedRow
    rw [binaryDigit_xorRange]
    simp only [Fintype.sum_prod_type,Fintype.sum_sum_type,A,tangentMatrix, varWord]
    apply Finset.sum_congr rfl
    intro t _
    simp only [Int.cast_ite,Int.cast_zero,ite_mul,zero_mul,Finset.sum_ite_eq',
      Finset.mem_univ,if_true, X,Y,Z,entry]
    simp only [binaryDigit_xor]
    cases hx : (x[t.val]!).testBit i <;> cases hy : (y[t.val]!).testBit j <;>
      cases hz : (z[t.val]!).testBit k <;>
      simp [binaryDigit]
      <;> abel
  refine ⟨(fun t i => X t i),(fun t j => Y t j),(fun t k => Z t k),fun T => ?_⟩
  obtain ⟨g,hg⟩ := h (fun row => T row.1 row.2.1 row.2.2)
  refine ⟨(fun t i => g (t,.inl i)),(fun t j => g (t,.inr (.inl j))),
    (fun t k => g (t,.inr (.inr k))),fun i j k => ?_⟩
  have eq := congrFun hg (i,j,k)
  rw [← eq]
  simp [A,Matrix.mulVec,dotProduct,Fintype.sum_prod_type,Fintype.sum_sum_type,
    tangentMatrix,Matrix.map_apply,apply_ite,Finset.sum_add_distrib,mul_comm,mul_left_comm,mul_assoc,add_assoc]

#print axioms spans_of_packed
end TensorModularMinor
