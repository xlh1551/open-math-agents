import EdelCover

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem edel_scale (len : i+j=4) (bd : 13^(n+i)*D≤R*16^(n+i)) :
    13^(n+4)*D≤13^j*16^i*R*16^n := by
  calc
    _ = 13^j*(13^(n+i)*D) := by rw [←len,pow_add,pow_add,pow_add];ring
    _ ≤ 13^j*(R*16^(n+i)) := Nat.mul_le_mul_left _ bd
    _ = _ := by rw [pow_add];ring

theorem edel_count (k r : ℕ) (lt : r<1001) :
    13^k*(edelWords r k).card≤edelWeight r*16^k := by
  induction k using Nat.strong_induction_on generalizing r with
  | h k ih =>
    by_cases good : EdelUnit r
    · obtain ⟨low,row⟩ := edel_check edel_rows lt good
      by_cases small : k<4
      · have seed : 13^k*2^k≤5*16^k := by interval_cases k <;> decide
        have size : (edelWords r k).card≤2^k := (card_filter_le _ _).trans_eq (card_range _)
        exact (Nat.mul_le_mul_left _ size).trans (seed.trans (Nat.mul_le_mul_right _ low))
      obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 4≤k)
      have one := edel_scale (n:=n) (i:=3) (j:=1) (by decide)
        (ih (n+3) (by omega) (edelF r) (Nat.mod_lt _ (by decide)))
      have four := edel_scale (n:=n) (i:=0) (j:=4) (by decide)
        (ih (n+0) (by omega) (edelG r) (Nat.mod_lt _ (by decide)))
      apply (Nat.mul_le_mul_left _ (edel_card_step r n)).trans
      rw [mul_add]
      apply (Nat.add_le_add one four).trans
      rw [←add_mul,pow_add 16 n 4,mul_comm (16^n),←mul_assoc,mul_comm (edelWeight r) (16^4)]
      exact Nat.mul_le_mul_right _ row
    rw [edel_blank good,card_empty,mul_zero]
    exact Nat.zero_le _

#print axioms edel_scale
#print axioms edel_count

end FiveSeedForest
