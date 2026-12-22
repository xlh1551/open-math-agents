import AniseAverage

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem anise_omit (hg : g∈zephyrGaps Z) : zephyrOmit g∈Icc 1 (6*Z) := by
  obtain ⟨range,odd⟩ := mem_filter.mp hg
  obtain ⟨lo,hi⟩ := mem_Icc.mp range
  rw [Nat.odd_iff] at odd
  rw [mem_Icc]
  unfold zephyrOmit
  omega

theorem anise_fiber (Z R : ℕ) :
    ((zephyrGaps Z).filter fun g => zephyrOmit g = R).card≤2 := by
  apply le_trans _ (card_le_two (a:=3) (b:=R/6+4))
  refine card_le_card fun g hg => ?_
  obtain ⟨gap,eq⟩ := mem_filter.mp hg
  have low := (mem_Icc.mp (mem_filter.mp gap).1).1
  simp only [mem_insert,mem_singleton]
  unfold zephyrOmit at eq
  omega

theorem anise_gaps (Z : ℕ) :
    (∑ g∈zephyrGaps Z,aniseSigma (zephyrOmit g)^2) ≤ 96*Z := by
  rw [←sum_fiberwise_of_maps_to' (fun _ h => anise_omit (Z:=Z) h) (fun R => aniseSigma R^2)]
  calc
    _ ≤ ∑ R∈Icc 1 (6*Z),2*aniseSigma R^2 := by
      refine sum_le_sum fun R _ => ?_
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast anise_fiber Z R) (sq_nonneg _)
    _ ≤ _ := by
      rw [←mul_sum]
      refine (mul_le_mul_of_nonneg_left (anise_average (6*Z)) (by norm_num : (0:ℚ)≤2)).trans ?_
      push_cast
      exact le_of_eq (by ring)

#print axioms anise_omit
#print axioms anise_fiber
#print axioms anise_gaps

end FiveSeedForest
