import AniseProduct

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem anise_second (X g : ℕ) :
    aniseFree X g ^ 2 ≤ aniseSquare X * zephyrMassSum (X^2) g := by
  let w : ℕ × ℕ → ℚ := fun p => (1:ℚ)/p.1*(1/p.2)
  have eq : aniseFree X g ^ 2 = ∑ p∈zephyrDivisors X g ×ˢ zephyrDivisors X g,w p := by
    unfold aniseFree w
    rw [pow_two,sum_mul_sum,sum_product]
  rw [eq]
  refine (anise_cover _ _ aniseDecode w (fun _ => by unfold w;positivity)
    (anise_pairs_cover X g)).trans ?_
  unfold anisePairs aniseSquare zephyrMassSum
  rw [sum_product,sum_mul]
  refine sum_le_sum fun k _ => ?_
  rw [sum_sigma,mul_sum]
  refine sum_le_sum fun d hd => ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (anise_divisor_mass (mem_filter.mp hd).2.1) (by positivity : 0≤(1:ℚ)/(k:ℚ)^2))
  rw [mul_sum]
  exact le_of_eq (sum_congr rfl fun x hx => anise_pairs_weight k hx)

#print axioms anise_second

end FiveSeedForest
