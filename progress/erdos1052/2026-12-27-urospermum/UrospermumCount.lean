import UrospermumCodes
import UrospermumBudget

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H J K L M P W Z N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

attribute [local irreducible] mhnPrior_quillAll

theorem uro_codes_card (R b : ℕ) :
    (uroCodes R b).card≤2^(b+1)*((2*R+1)*(2*(2*(2*(776057*2^((5*R+17)/18)))))) := by
  unfold uroCodes
  simp only [card_product,card_range]
  apply Nat.mul_le_mul_left
  apply Nat.mul_le_mul_left
  apply Nat.mul_le_mul_left
  apply Nat.mul_le_mul_left
  apply Nat.mul_le_mul_left
  exact (card_filter_le _ _).trans (mhn_words R)

theorem uro_layer_card (br : B+3≤R) (bb : b≤B) :
    (uroLayer R B b).card≤(2*R+1)*8*776057*2^((5*R+17)/18)*2^(B+3) := by
  unfold uroLayer
  apply card_biUnion_le.trans
  apply (sum_le_sum (s:=uroCodes R b) (fun _ hx => uro_row_card (K:=B-b) (by omega) hx)).trans
  rw [sum_const,smul_eq_mul]
  apply (Nat.mul_le_mul_right _ (uro_codes_card R b)).trans
  rw [show (2:ℕ)^(B+3)=2^(b+1)*2^(B-b+2) by rw [←pow_add,show b+1+(B-b+2)=B+3 by omega]]
  exact le_of_eq (by ring)

theorem uro_all_card (h : UroBudget R B f) : (uroAll R B).card≤2^(28+f) := by
  unfold uroAll
  apply card_biUnion_le.trans
  apply (sum_le_sum (s:=range (B+1)) (fun _ hb =>
    uro_layer_card h.2.1 (Nat.le_of_lt_succ (mem_range.mp hb)))).trans
  rw [sum_const,smul_eq_mul,card_range]
  apply le_trans _ h.2.2.2.2
  exact le_of_eq (by ring)

#print axioms uro_codes_card
#print axioms uro_layer_card
#print axioms uro_all_card

end FiveSeedForest
