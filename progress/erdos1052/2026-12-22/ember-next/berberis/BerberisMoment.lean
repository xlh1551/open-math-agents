import BerberisSeries

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem berberis_four (m : ℕ) :
    aniseSigma m^4 ≤ 4*∑ b∈m.divisors,aniseHarmonic b^3*(1/b) := by
  have h := berberis_sorted m.divisors
    (fun _ h => Nat.pos_of_mem_divisors h) 3
  norm_num [aniseSigma] at h ⊢
  exact h

theorem berberis_multiples (Y : ℕ) :
    (∑ m∈Icc 1 Y,aniseSigma m^4) ≤
      4*Y*∑ b∈Icc 1 Y,aniseHarmonic b^3*(1/(b:ℚ)^2) := by
  refine (sum_le_sum fun m (_ : m∈Icc 1 Y) => berberis_four m).trans ?_
  rw [←mul_sum,anise_exchange Y (fun b => aniseHarmonic b^3*(1/b)),mul_assoc _ (Y:ℚ)]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  rw [mul_sum]
  refine sum_le_sum fun b _ => ?_
  have hn : 0≤aniseHarmonic b := sum_nonneg fun _ _ => by positivity
  refine (mul_le_mul_of_nonneg_right Nat.cast_div_le
    (by positivity : 0≤aniseHarmonic b^3*(1/b))).trans ?_
  exact le_of_eq (by simp only [div_eq_mul_inv];ring)


theorem berberis_moment (Y : ℕ) :
    (∑ m∈Icc 1 Y,aniseSigma m^4) ≤ 384*Y := by
  refine (berberis_multiples Y).trans ?_
  exact (mul_le_mul_of_nonneg_left (berberis_three Y)
    (by positivity : (0:ℚ)≤4*Y)).trans (le_of_eq (by ring))

#print axioms berberis_four
#print axioms berberis_multiples
#print axioms berberis_moment

end FiveSeedForest
