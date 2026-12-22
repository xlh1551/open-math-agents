import BerberisOrder

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

def berberisSeries (k Y : ℕ) : ℚ :=
  ∑ b∈Icc 1 Y, aniseHarmonic b^k*(1/(b:ℚ)^2)

theorem berberis_series (k Y : ℕ) :
    berberisSeries (k+1) Y ≤ 2*(k+1:ℚ)*berberisSeries k Y := by
  have eq (b a : ℕ) : b∈Icc 1 Y ∧ a∈Icc 1 b ↔ b∈Icc a Y ∧ a∈Icc 1 Y := by
    simp only [mem_Icc]
    omega
  unfold berberisSeries
  calc
    _ ≤ ∑ b∈Icc 1 Y, (k+1:ℚ) * (∑ a∈Icc 1 b,
        aniseHarmonic a^k*(1/a)) * (1/(b:ℚ)^2) := by
      refine sum_le_sum fun b _ => ?_
      exact mul_le_mul_of_nonneg_right
        (berberis_sorted (Icc 1 b) (fun _ h => (mem_Icc.mp h).1) k) (by positivity)
    _ = (k+1:ℚ) * ∑ a∈Icc 1 Y, (aniseHarmonic a^k*(1/a)) *
        ∑ b∈Icc a Y, (1:ℚ)/(b:ℚ)^2 := by
      simp only [mul_assoc,←Finset.mul_sum]
      congr 1
      simp only [Finset.sum_mul]
      rw [sum_comm' eq]
      simp only [Finset.mul_sum,mul_assoc]
    _ ≤ (k+1:ℚ) * ∑ a∈Icc 1 Y, 2*(aniseHarmonic a^k*(1/(a:ℚ)^2)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      refine sum_le_sum fun a ha => ?_
      obtain ⟨pos,le⟩ := mem_Icc.mp ha
      have hn := berberis_harmonic a
      apply (mul_le_mul_of_nonneg_left (anise_tail pos le)
        (by positivity : 0≤aniseHarmonic a^k*(1/a))).trans
      exact le_of_eq (by simp only [div_eq_mul_inv];ring)
    _ = _ := by rw [←Finset.mul_sum]; ring

theorem berberis_three (Y : ℕ) : berberisSeries 3 Y ≤ 96 := by
  have base : berberisSeries 0 Y ≤ 2 := by
    simpa [berberisSeries,aniseSquare] using anise_square_le Y
  have a := berberis_series 0 Y
  have b := berberis_series 1 Y
  have c := berberis_series 2 Y
  norm_num at a b c
  linarith

#print axioms berberis_series
#print axioms berberis_three

end FiveSeedForest
