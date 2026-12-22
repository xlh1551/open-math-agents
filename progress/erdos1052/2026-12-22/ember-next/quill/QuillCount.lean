import QuillCover

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem quill_scale (len : i+j=4) (bd : 33^(n+i)*D≤R*40^(n+i)) :
    33^(n+4)*D≤33^j*40^i*R*40^n := by
  calc
    _ = 33^j*(33^(n+i)*D) := by rw [←len,pow_add,pow_add,pow_add];ring
    _ ≤ 33^j*(R*40^(n+i)) := Nat.mul_le_mul_left _ bd
    _ = _ := by rw [pow_add];ring

theorem quill_count (k r : ℕ) (lt : r<17017) :
    33^k*(quillWords r k).card≤quillWeight r*40^k := by
  induction k using Nat.strong_induction_on generalizing r with
  | h k ih =>
    by_cases good : QuillUnit r
    · obtain ⟨low,row⟩ := quill_check quill_rows lt good
      by_cases small : k<4
      · have seed : 33^k*2^k≤5*40^k := by interval_cases k <;> decide
        have size : (quillWords r k).card≤2^k := (card_filter_le _ _).trans_eq (card_range _)
        exact (Nat.mul_le_mul_left _ size).trans (seed.trans (Nat.mul_le_mul_right _ low))
      obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 4≤k)
      have one := quill_scale (n:=n) (i:=3) (j:=1) (by decide)
        (ih (n+3) (by omega) (quillF r) (Nat.mod_lt _ (by decide)))
      have four := quill_scale (n:=n) (i:=0) (j:=4) (by decide)
        (ih (n+0) (by omega) (quillG r) (Nat.mod_lt _ (by decide)))
      apply (Nat.mul_le_mul_left _ (quill_card_step r n)).trans
      rw [mul_add]
      apply (Nat.add_le_add one four).trans
      rw [←add_mul,pow_add 40 n 4,mul_comm (40^n),←mul_assoc,mul_comm (quillWeight r) (40^4)]
      exact Nat.mul_le_mul_right _ row
    rw [quill_blank good,card_empty,mul_zero]
    exact Nat.zero_le _

#print axioms quill_scale
#print axioms quill_count

end FiveSeedForest
