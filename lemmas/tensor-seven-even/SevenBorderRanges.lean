import TensorFixedBorderRect
namespace TensorFixedBorder
def spanRange (P : ℕ → Prop) (s n : ℕ) := ∀ j : Fin n, P (s+j.val)
theorem mergeRange (P : ℕ → Prop) (s k l : ℕ) (a : spanRange P s k) (b : spanRange P (s+k) l) :
    spanRange P s (k+l) := by
  intro j
  by_cases h : j.val<k
  · exact a ⟨j.val,h⟩
  · have e := b ⟨j.val-k,by omega⟩
    simpa only [show s+k+(j.val-k)=s+j.val by omega] using e
end TensorFixedBorder
