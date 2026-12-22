import SedgeBox

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {α β γ δ : ℤ}

theorem sedge_scale (c : ℤ) (H : SedgeBox U R N k α h) :
    SedgeBox U R N k (c*α) (c.natAbs*h) := by
  intro i b hb
  obtain ⟨z,eq,sz⟩ := H i b hb
  refine ⟨c*z,?_,?_⟩
  · rw [mul_assoc c,mul_assoc c]
    exact eq.mul_left c
  rw [Int.natAbs_mul,mul_left_comm,mul_assoc c.natAbs]
  exact Nat.mul_le_mul_left _ sz

theorem sedge_add (H : SedgeBox U R N k α h) (J : SedgeBox U R N k β m) :
    SedgeBox U R N k (α+β) (h+m) := by
  intro i b hb
  obtain ⟨z,eq,sz⟩ := H i b hb
  obtain ⟨w,ef,sw⟩ := J i b hb
  refine ⟨z+w,?_,?_⟩
  · rw [add_mul,add_mul]
    exact eq.add ef
  apply (Nat.mul_le_mul_left _ (Int.natAbs_add_le z w)).trans
  rw [mul_add,add_mul]
  exact Nat.add_le_add sz sw

theorem sedge_sub (H : SedgeBox U R N k α h) (J : SedgeBox U R N k β m) :
    SedgeBox U R N k (α-β) (h+m) := by
  have h' := sedge_add H (sedge_scale (-1) J)
  simpa [sub_eq_add_neg] using h'

#print axioms sedge_scale
#print axioms sedge_add
#print axioms sedge_sub

end FiveSeedForest
