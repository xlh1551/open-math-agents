import AniseDyadic

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem anise_step (hn : 0<n) :
    (1:ℚ)/(n:ℚ)^2 ≤ -(2:ℚ)/((n:ℚ)+1) - -(2:ℚ)/n := by
  have h : (1:ℚ)≤n := by exact_mod_cast hn
  field_simp
  linarith

theorem anise_tail (ha : 0<a) (le : a≤Y) :
    (∑ n∈Icc a Y,(1:ℚ)/(n:ℚ)^2) ≤ 2/a := by
  calc
    _ ≤ ∑ n∈Icc a Y, (-(2:ℚ)/((n+1:ℕ):ℚ) - -(2:ℚ)/n) := by
      refine sum_le_sum fun n hn => ?_
      rw [Nat.cast_add,Nat.cast_one]
      exact anise_step (ha.trans_le (mem_Icc.mp hn).1)
    _ = -(2:ℚ)/((Y+1:ℕ):ℚ) - -(2:ℚ)/a := sum_Icc_sub le (fun b => -(2:ℚ)/b)
    _ ≤ _ := by
      rw [neg_div,neg_div,sub_eq_add_neg,neg_neg]
      exact add_le_of_nonpos_left (neg_nonpos.mpr (by positivity))

theorem anise_square_le (X : ℕ) : aniseSquare X≤2 := by
  by_cases z : X=0
  · subst X
    norm_num [aniseSquare]
  simpa [aniseSquare] using anise_tail (a:=1) (by decide) (by omega : 1≤X)

#print axioms anise_step
#print axioms anise_tail
#print axioms anise_square_le

end FiveSeedForest
