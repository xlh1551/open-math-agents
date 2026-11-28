import TensorSliceBlockCount
namespace TensorSliceBlock

/-- An initial whole block and one four-slice block for the next format
suffice along a complete residue class of the first dimension. -/
theorem family {n b r k : ℕ} (start : Block n n b r le_rfl)
    (tile : Block (n+4) 4 (b+2) k (by omega)) (t : ℕ) :
    Block (n+4*t) (n+4*t) (b+2*t) (r+k*t) le_rfl := by
  induction t with
  | zero => simpa using start
  | succ t ih =>
    have core := add_foreign (p:=n+4*t) (n:=n+4*t) (b:=b+2*t) le_rfl ih 2
    have edge := add_foreign (p:=4) (n:=n+4) (b:=b+2) (by omega) tile (2*t)
    have edge' : Block ((n+4*t)+4) 4 ((b+2*t)+2) k (by omega) := by
      simpa only [show n+4+2*(2*t)=n+4*t+4 by omega,show b+2+2*t=b+2*t+2 by omega] using edge
    have next := merge_four core edge'
    simpa only [Nat.mul_succ,Nat.add_assoc] using next

end TensorSliceBlock
#print axioms TensorSliceBlock.family
