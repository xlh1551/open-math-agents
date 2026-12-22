import AniseBound

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

def aniseTerm (a b : ℕ) : ℚ := if a≤b then (1:ℚ)/a*(1/b) else 0

theorem anise_order (a b : ℕ) :
    (1:ℚ)/a*(1/b) ≤ aniseTerm a b + aniseTerm b a := by
  unfold aniseTerm
  by_cases le : a≤b
  · rw [if_pos le]
    exact le_add_of_nonneg_right (by split <;> positivity)
  rw [if_neg le,if_pos (by omega : b≤a),zero_add,mul_comm]

theorem anise_inner (m b : ℕ) :
    (∑ a∈m.divisors,aniseTerm a b) ≤ aniseHarmonic b*(1/b) := by
  unfold aniseTerm aniseHarmonic
  rw [←sum_filter,sum_mul]
  apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => by positivity)
  intro a ha
  obtain ⟨dvd,le⟩ := mem_filter.mp ha
  exact mem_Icc.mpr ⟨Nat.pos_of_mem_divisors dvd,le⟩

theorem anise_sorted (m : ℕ) :
    aniseSigma m ^ 2 ≤ 2 * ∑ b∈m.divisors,aniseHarmonic b*(1/b) := by
  unfold aniseSigma
  rw [pow_two,sum_mul_sum]
  calc
    _ ≤ ∑ a∈m.divisors,∑ b∈m.divisors,(aniseTerm a b + aniseTerm b a) :=
      sum_le_sum fun a _ => sum_le_sum fun b _ => anise_order a b
    _ = 2 * ∑ b∈m.divisors,∑ a∈m.divisors,aniseTerm a b := by
      simp only [sum_add_distrib,two_mul]
      rw [sum_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left (sum_le_sum fun b _ => anise_inner m b) (by norm_num)

#print axioms anise_order
#print axioms anise_inner
#print axioms anise_sorted

end FiveSeedForest
