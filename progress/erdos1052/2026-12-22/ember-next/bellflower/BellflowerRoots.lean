import BellflowerScale

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem bell_roots (large : 2 ≤ U) (lo : 2*U^2 < 4*(1+2*T^2)) (hi : 1+2*T^2 < 2*U^2) :
    U ≤ 2*T ∧ T < U := by
  constructor
  · by_contra! no
    have cmp := Nat.pow_le_pow_left (show 2*T+1 ≤ U by omega) 2
    by_cases zero : T=0
    · subst T
      nlinarith [Nat.pow_le_pow_left large 2]
    nlinarith
  · by_contra! no
    have cmp := Nat.pow_le_pow_left no 2
    omega

theorem bell_edges (up : 0 < U) (lo : U ≤ 2*T) (hi : T < U) :
    (4*U*T+1)^2+1 ≤ (4*U*T)^2+8*U^2 ∧
    (4*U*T)^2+8*U^2 < (4*U*T+2)^2 := by
  constructor
  · nlinarith only [Nat.mul_le_mul_left U (show T+1 ≤ U from hi), up]
  · nlinarith only [Nat.mul_le_mul_left U lo]

#print axioms bell_roots
#print axioms bell_edges

end FiveSeedForest
