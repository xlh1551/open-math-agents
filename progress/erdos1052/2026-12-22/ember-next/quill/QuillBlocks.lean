import QuillStrip

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem quill_total {α : Type} [DecidableEq α] (S : ℕ → Finset α) (A : ℕ)
    (bound : ∀i,33^i*(S i).card≤A*40^i) (t : ℕ) :
    33^t*(poppyBlocks S t).card≤8*A*40^t := by
  induction t with
  | zero =>
    rw [poppyBlocks]
    apply (Nat.mul_le_mul_left _ card_image_le).trans
    exact (bound 0).trans (by omega)
  | succ t ih =>
    have le : (poppyBlocks S (t+1)).card≤(poppyBlocks S t).card+(S (t+1)).card := by
      rw [poppyBlocks]
      exact (card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)
    apply (Nat.mul_le_mul_left _ le).trans
    rw [mul_add]
    apply (Nat.add_le_add_left (bound (t+1)) _).trans
    rw [pow_succ,pow_succ,mul_right_comm]
    rw [←mul_assoc A,←mul_assoc (8*A),mul_assoc 8 A]
    rw [mul_assoc 8 A] at ih
    omega

#print axioms quill_total

end FiveSeedForest
