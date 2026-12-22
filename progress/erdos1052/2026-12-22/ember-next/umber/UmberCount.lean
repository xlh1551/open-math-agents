import UmberCover

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem umber_union (N b t : ℕ) (cap : N≤(2^b)^5) (small : b*t*M≤N)
    (pos : 0<b) (tb : t<5*b) {E : Finset ℕ}
    (sub : E⊆Icc 1 M ∪ umberCover N b) : t*E.card≤160*N := by
  have step := (card_le_card sub).trans (card_union_le _ _)
  rw [Nat.card_Icc,show M+1-1=M by omega] at step
  apply Nat.le_of_mul_le_mul_left _ pos
  calc
    _ ≤ b*(t*(M+(umberCover N b).card)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ step)
    _ = b*t*M+t*(b*(umberCover N b).card) := by ring
    _ ≤ N+t*(32*N) := Nat.add_le_add small (Nat.mul_le_mul_left _ (umber_cover_bound cap))
    _ = (1+32*t)*N := by ring
    _ ≤ 160*b*N := Nat.mul_le_mul_right _ (by omega)
    _ = _ := by ring

#print axioms umber_union

end FiveSeedForest
