import QuillProduct

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem quill_between {P : ℕ} (lower : P*d<n) (upper : n<(P+1)*d) :
    ¬d∣n := by
  rintro ⟨k,rfl⟩
  rw [mul_comm d k] at lower upper
  have := Nat.lt_of_mul_lt_mul_right lower
  have := Nat.lt_of_mul_lt_mul_right upper
  omega

theorem quill_gap (base : 2≤e) (size : 2≤j) (le : d≤2^j)
    (close : 4*2^(e-j)*(2^j-d)≤2^j) :
    ¬d∣2^e+1 := by
  have low : 4≤2^j := Nat.pow_le_pow_right (by decide : 0<2) size
  have coarse : 3*2^j≤4*d := by
    have p : 1≤2^(e-j) := Nat.one_le_pow _ _ (by decide)
    have a := (Nat.mul_le_mul_right (2^j-d) (Nat.mul_le_mul_left 4 p)).trans close
    omega
  rcases le_or_gt j e with h|h
  · have together : 2^(e-j)*2^j=2^e := by rw [←pow_add,Nat.sub_add_cancel h]
    have diff : 4*2^e-4*(2^(e-j)*d)≤2^j := by
      rw [mul_assoc,Nat.mul_sub_left_distrib,together,Nat.mul_sub_left_distrib] at close
      exact close
    apply quill_between (P:=2^(e-j))
    · exact Nat.lt_succ_of_le ((Nat.mul_le_mul_left _ le).trans_eq together)
    rw [add_mul,one_mul]
    omega
  intro dvd
  have large : 4≤2^e := Nat.pow_le_pow_right (by decide : 0<2) base
  have twice : 2*2^e≤2^j := by
    rw [←pow_succ']
    exact Nat.pow_le_pow_right (by decide) h
  have := Nat.le_of_dvd (Nat.succ_pos _) dvd
  omega

theorem quill_obstruction (base : 2≤e) (size : 2≤j+k)
    (da : d≤2^j) (fb : f≤2^k)
    (left : 8*2^(e-(j+k))*(2^j-d)≤2^j)
    (right : 8*2^(e-(j+k))*(2^k-f)≤2^k) :
    ¬d*f∣2^e+1 := by
  apply quill_gap base size
  · rw [pow_add]
    exact Nat.mul_le_mul da fb
  rw [pow_add]
  exact quill_product da fb left right

#print axioms quill_between
#print axioms quill_gap
#print axioms quill_obstruction

end FiveSeedForest
