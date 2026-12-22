import OrchidRelative

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

noncomputable def poppyBlocks {α : Type} [DecidableEq α] (S : ℕ → Finset α) : ℕ → Finset (ℕ × α)
  | 0 => (S 0).image (fun x => (0,x))
  | i+1 => poppyBlocks S i ∪ (S (i+1)).image (fun x => (i+1,x))

theorem poppy_member {α : Type} [DecidableEq α] (S : ℕ → Finset α) {x : α}
    (le : m ≤ i) (hx : x∈S m) : (m,x)∈poppyBlocks S i := by
  induction i,le using Nat.le_induction with
  | base =>
    cases m with
    | zero => exact mem_image.mpr ⟨_,hx,rfl⟩
    | succ m => rw [poppyBlocks];exact mem_union_right _ (mem_image.mpr ⟨_,hx,rfl⟩)
  | succ i _ ih =>
    rw [poppyBlocks]
    exact mem_union_left _ ih

theorem poppy_total {α : Type} [DecidableEq α] (S : ℕ → Finset α) (A : ℕ)
    (bound : ∀i,13^i*(S i).card≤A*16^i) (t : ℕ) :
    13^t*(poppyBlocks S t).card≤8*A*16^t := by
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

#print axioms poppy_member
#print axioms poppy_total

end FiveSeedForest
