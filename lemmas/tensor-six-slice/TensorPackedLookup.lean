import TensorPacked

namespace TensorModularMinor

/-- Use a lookup function so that large right inverses can be stored in separate blocks. -/
def packedRowFn (a b c r : ℕ) (x y z : Array ℕ) (W : ℕ → ℕ) (i j k : ℕ) : ℕ :=
  xorRange r fun t =>
    let off := t.val*(a+b+c)
    let xi := (x[t.val]!).testBit i
    let yj := (y[t.val]!).testBit j
    let zk := (z[t.val]!).testBit k
    (if yj && zk then W (off+i) else 0) ^^^
    (if xi && zk then W (off+a+j) else 0) ^^^
    (if xi && yj then W (off+a+b+k) else 0)

private theorem fn_eq (a b c r : ℕ) (x y z : Array ℕ) (W : ℕ → ℕ)
    (i : Fin a) (j : Fin b) (k : Fin c) :
    packedRow a b c r x y z (Array.ofFn (fun t : Fin (r*(a+b+c)) => W t)) i j k =
      packedRowFn a b c r x y z W i j k := by
  unfold packedRow packedRowFn
  congr 1
  funext t
  have limit : (t.val+1)*(a+b+c) ≤ r*(a+b+c) :=
    Nat.mul_le_mul_right _ t.isLt
  rw [Nat.add_mul,one_mul] at limit
  have bound₁ : t.val*(a+b+c)+i.val < r*(a+b+c) := by omega
  have bound₂ : t.val*(a+b+c)+a+j.val < r*(a+b+c) := by omega
  have bound₃ : t.val*(a+b+c)+a+b+k.val < r*(a+b+c) := by omega
  simp [getElem!_pos, bound₁,bound₂,bound₃]

theorem spans_of_lookup (a b c r : ℕ) (x y z : Array ℕ) (W : ℕ → ℕ)
    (cert : ∀ i : Fin a, ∀ j : Fin b, ∀ k : Fin c,
      packedRowFn a b c r x y z W i j k = 2^(rowIndex (i,j,k))) :
    ∃ X : Fin r → Fin a → ℂ, ∃ Y : Fin r → Fin b → ℂ, ∃ Z : Fin r → Fin c → ℂ,
      ∀ T : Fin a → Fin b → Fin c → ℂ, ∃ u : Fin r → Fin a → ℂ,
      ∃ v : Fin r → Fin b → ℂ, ∃ w : Fin r → Fin c → ℂ, ∀ i j k, T i j k =
        ∑ t, (u t i*(Y t j*Z t k) + X t i*(v t j*Z t k) + X t i*(Y t j*w t k)) := by
  apply spans_of_packed a b c r x y z (Array.ofFn (fun t : Fin (r*(a+b+c)) => W t))
  intro i j k
  rw [fn_eq]
  exact cert i j k

#print axioms spans_of_lookup
end TensorModularMinor
