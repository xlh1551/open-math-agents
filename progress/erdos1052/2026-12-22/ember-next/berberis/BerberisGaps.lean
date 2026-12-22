import BerberisMoment

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem berberis_gaps (t : ℕ) :
    (∑ g∈zephyrGaps t,aniseSigma (zephyrOmit g)^4) ≤ 4608*t := by
  rw [←sum_fiberwise_of_maps_to' (fun _ h => anise_omit (Z:=t) h) (fun R => aniseSigma R^4)]
  calc
    _ ≤ ∑ R∈Icc 1 (6*t),2*aniseSigma R^4 := by
      refine sum_le_sum fun R _ => ?_
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast anise_fiber t R)
        (by positivity)
    _ ≤ _ := by
      rw [←mul_sum]
      refine (mul_le_mul_of_nonneg_left (berberis_moment (6*t)) (by norm_num : (0:ℚ)≤2)).trans ?_
      push_cast
      exact le_of_eq (by ring)

theorem berberis_cauchy {G : Finset ℕ} (le : ∀g∈G,g≤t) :
    (asterSum G)^2 ≤ 4608*t*G.card := by
  have sub : asterGaps G ⊆ zephyrGaps t := by
    intro g hg
    obtain ⟨mem,lo,odd⟩ := mem_filter.mp hg
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨lo,le g mem⟩,odd⟩
  have upper : (∑g∈asterGaps G,aniseSigma (zephyrOmit g)^4) ≤ 4608*t :=
    (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity)).trans (berberis_gaps t)
  have aux := Finset.sum_mul_sq_le_sq_mul_sq (asterGaps G)
    (fun g => aniseSigma (zephyrOmit g)^2) (fun _ => (1:ℚ))
  simp only [mul_one,one_pow,sum_const,nsmul_eq_mul,←pow_mul,show 2*2=4 by decide] at aux
  exact aux.trans (mul_le_mul upper
    (by exact_mod_cast card_le_card (show asterGaps G ⊆ G from filter_subset _ _))
    (Nat.cast_nonneg _) (by positivity))

#print axioms berberis_gaps
#print axioms berberis_cauchy

end FiveSeedForest
