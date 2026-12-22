import AniseFirst

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem anise_divisors (hsq : Squarefree d) :
    d.divisors.card ≤ 2^d.primeFactors.card := by
  rw [←card_powerset]
  refine card_le_card_of_injOn Nat.primeFactors ?_ ?_
  · intro x hx
    exact mem_powerset.mpr (Nat.primeFactors_mono (Nat.mem_divisors.mp hx).1 hsq.ne_zero)
  intro x hx y hy eq
  have sx := hsq.squarefree_of_dvd (Nat.mem_divisors.mp hx).1
  have sy := hsq.squarefree_of_dvd (Nat.mem_divisors.mp hy).1
  rw [←Nat.prod_primeFactors_of_squarefree sx,←Nat.prod_primeFactors_of_squarefree sy,eq]

theorem anise_divisor_mass (hsq : Squarefree d) :
    (∑ _x∈d.divisors,(1:ℚ)/d) ≤ zephyrMass d := by
  unfold zephyrMass
  rw [sum_const,nsmul_eq_mul,mul_one_div]
  exact div_le_div_of_nonneg_right (by exact_mod_cast anise_divisors hsq) (by positivity)

#print axioms anise_divisors
#print axioms anise_divisor_mass

end FiveSeedForest
