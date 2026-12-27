import LimoniumLevel
import LimoniumGrowth

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem lmn_level_bound (R i : ℕ) :
    68*882^(i+1)*(lmnLevel R i).card≤41*2^R*841^i := by
  rcases le_or_gt (23+2*i) R with le|lt
  · have decay := lmn_decay i (R-(23+2*i))
    rw [Nat.sub_add_cancel le] at decay
    exact (Nat.mul_le_mul_left _ (lmn_level_card R i le)).trans decay
  rw [lmn_level_empty R i lt,card_empty,mul_zero]
  exact Nat.zero_le _

noncomputable def lmnTail (R i : ℕ) : ℕ → Finset ℕ
  | 0 => ∅
  | k+1 => lmnLevel R i ∪ lmnTail R (i+1) k

theorem lmn_tail_mem (hi : i≤j) (len : j < i + k) (hit : r∈lmnLevel R j) :
    r∈lmnTail R i k := by
  induction k generalizing i with
  | zero => omega
  | succ k ih =>
    rw [lmnTail]
    rcases hi.eq_or_lt with eq|lt
    · subst j
      exact mem_union_left _ hit
    exact mem_union_right _ (ih (by omega) (by omega))

theorem lmn_tail_card (R i k : ℕ) : 68*882^i*(lmnTail R i k).card≤2^R*841^i := by
  induction k generalizing i with
  | zero => simp [lmnTail]
  | succ k ih =>
    rw [lmnTail]
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0<(882:ℕ))
    calc
      _ = 68*882^(i+1)*(lmnLevel R i ∪ lmnTail R (i+1) k).card := by ring
      _ ≤ 68*882^(i+1)*((lmnLevel R i).card+(lmnTail R (i+1) k).card) :=
        Nat.mul_le_mul_left _ (card_union_le _ _)
      _ ≤ 41*2^R*841^i+2^R*841^(i+1) := by
        rw [mul_add]
        exact Nat.add_le_add (lmn_level_bound R i) (ih (i+1))
      _ = _ := by ring

#print axioms lmn_level_bound
#print axioms lmn_tail_mem
#print axioms lmn_tail_card

end FiveSeedForest
