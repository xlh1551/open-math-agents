import AniseMultiples

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem anise_series (Y : ℕ) :
    (∑ b∈Icc 1 Y,aniseHarmonic b*(1/(b:ℚ)^2)) ≤ 4 := by
  have eq (b a : ℕ) : b∈Icc 1 Y ∧ a∈Icc 1 b ↔ b∈Icc a Y ∧ a∈Icc 1 Y := by
    simp only [mem_Icc]
    omega
  unfold aniseHarmonic
  simp only [sum_mul]
  rw [sum_comm' eq]
  calc
    _ ≤ ∑ a∈Icc 1 Y,2*((1:ℚ)/(a:ℚ)^2) := by
      refine sum_le_sum fun a ha => ?_
      rw [←mul_sum]
      obtain ⟨pos,le⟩ := mem_Icc.mp ha
      refine (mul_le_mul_of_nonneg_left (anise_tail pos le)
        (by positivity : (0:ℚ)≤1/a)).trans ?_
      exact le_of_eq (by simp only [div_eq_mul_inv];ring)
    _ = 2*aniseSquare Y := by rw [←mul_sum];rfl
    _ ≤ 4 := by linarith [anise_square_le Y]

theorem anise_average (Y : ℕ) :
    (∑ m∈Icc 1 Y,aniseSigma m^2) ≤ 8*Y := by
  refine (anise_multiples Y).trans ?_
  exact (mul_le_mul_of_nonneg_left (anise_series Y)
    (by positivity : (0:ℚ)≤2*Y)).trans (by exact le_of_eq (by ring))

#print axioms anise_series
#print axioms anise_average

end FiveSeedForest
