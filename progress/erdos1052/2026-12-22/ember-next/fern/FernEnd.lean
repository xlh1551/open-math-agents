import FernRun

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {x y z : ℤ}

theorem fern_end (H : RoseState u q w x y) (disc : (q:ℤ)^2≤4*2^u)
    (big : 1<q) (wu : w≤u) (id : (q:ℤ)*x-y=(2:ℤ)^w*z)
    (le : y^2≤((n:ℤ)+1)^2*(q*2^w)) :
    1<1+x*z ∧ 1+x*z≤2*((n:ℤ)+3)^2 ∧
    (2:ℤ)^(u-w)≤q*(1+x*z) ∧ (2:ℤ)^w≤q*(1+x*z) ∧
    4*(2:ℤ)^u*(x*z)^2≤(q:ℤ)^2*(1+x*z)^2 := by
  have term := rose_terminal H wu id
  have first := fern_first H disc le wu
  have second := fern_second H disc first wu id
  have xn : x≠0 := fun h => H.left (by rw [h];exact dvd_zero _)
  have zn : z≠0 := fun h => rose_nonzero H id (by rw [h];exact dvd_zero _)
  have pq : 0<(q:ℤ) := by omega
  have ht : 0<(q:ℤ)*(1+x*z) := by
    rw [←term]
    exact add_pos_of_pos_of_nonneg (by positivity) (by positivity)
  have good : 0<1+x*z := pos_of_mul_pos_right ht pq.le
  have nz := mul_ne_zero xn zn
  refine ⟨by omega,?_,?_,?_,?_⟩
  · apply le_of_mul_le_mul_left _ pq
    nlinarith only [term,first,second,mul_nonneg (Int.natCast_nonneg n) pq.le,pq]
  · rw [←term]
    exact (le_mul_of_one_le_right (by positivity) (acacia_one xn)).trans
      (le_add_of_nonneg_right (by positivity))
  · rw [←term]
    exact (le_mul_of_one_le_right (by positivity) (acacia_one zn)).trans
      (le_add_of_nonneg_left (by positivity))
  rw [←mul_pow,←term,show (2:ℤ)^u=2^(u-w)*2^w by rw [←pow_add,Nat.sub_add_cancel wu]]
  nlinarith only [sq_nonneg ((2:ℤ)^(u-w)*x^2-2^w*z^2)]

#print axioms fern_end

end FiveSeedForest
