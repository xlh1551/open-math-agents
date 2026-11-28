import TensorModularMinor

namespace TensorModularMinor
open Function Matrix
open scoped BigOperators

/-- A packed row of a matrix over the two-element field. -/
def binaryDigit (word j : ℕ) : ZMod 2 := if word.testBit j then 1 else 0

theorem binaryDigit_xor (a b j : ℕ) :
    binaryDigit (a ^^^ b) j = binaryDigit a j + binaryDigit b j := by
  simp only [binaryDigit,Nat.testBit_xor]
  cases a.testBit j <;> cases b.testBit j <;> decide

def xorRange : (n : ℕ) → (Fin n → ℕ) → ℕ
  | 0,_ => 0
  | n+1,f => xorRange n (fun i => f i.castSucc) ^^^ f (Fin.last n)

theorem binaryDigit_xorRange (n j : ℕ) (f : Fin n → ℕ) :
    binaryDigit (xorRange n f) j = ∑ i, binaryDigit (f i) j := by
  induction n with
  | zero => simp [xorRange,binaryDigit]
  | succ n ih => rw [xorRange,binaryDigit_xor,Fin.sum_univ_castSucc,ih]

private theorem singleton_bit (i j : ℕ) :
    binaryDigit (2^i) j = if i=j then 1 else 0 := by
  by_cases h : i=j
  · subst j; simp [binaryDigit]
  · simp [binaryDigit,Nat.testBit_two_pow_of_ne,h]

/-- An integer matrix with a packed binary right inverse is onto over the complex numbers. -/
theorem surjective_of_packed_inverse {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J]
    (A : Matrix I J ℤ) (B : J → ℕ) (index : I → ℕ) (injective : Injective index)
    (inverse : ∀ i k, ∑ j, (A i j : ZMod 2) * binaryDigit (B j) (index k) =
      binaryDigit (2^(index i)) (index k)) :
    Surjective (A.map (Int.castRingHom ℂ)).mulVec := by
  classical
  let W : Matrix J I ℤ := fun j i => if (B j).testBit (index i) then 1 else 0
  let D := A*W
  have unit : (Int.castRingHom (ZMod 2)).mapMatrix D = 1 := by
    ext i k
    change ((∑ j, A i j * W j k : ℤ) : ZMod 2) = (1 : Matrix I I (ZMod 2)) i k
    push_cast
    simpa [W,binaryDigit, Matrix.one_apply,apply_ite,injective.eq_iff,singleton_bit] using
      (inverse i k).trans (singleton_bit (index i) (index k))
  have ddet : ((D.submatrix id id).map (Int.castRingHom (ZMod 2))).det ≠ 0 := by
    change ((Int.castRingHom (ZMod 2)).mapMatrix D).det ≠ 0
    simp [unit]
  intro target
  obtain ⟨v,hv⟩ := surjective_of_binary_minor D id ddet target
  refine ⟨(W.map (Int.castRingHom ℂ)).mulVec v, ?_⟩
  rw [Matrix.mulVec_mulVec]
  rw [← Matrix.map_mul]
  exact hv

end TensorModularMinor
