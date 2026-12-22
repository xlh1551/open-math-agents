import WisteriaUniform

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {Q : ℕ} {α β γ δ ξ η : ℤ} {f g' : ℕ → ℤ}

theorem xanthium_coeff (amp : A≤2^r) (kp : k≤P) (qp : Q≤P) :
    (valerianBeta A k r * (Q:ℤ)).natAbs ≤ (2^(r+(P+3)))^2 := by
  have cap := Nat.lt_two_pow_self (n:=P)
  have prod := Nat.mul_le_mul amp (show k≤2^P by omega)
  have hi := Nat.le_mul_of_pos_right (2^r) (by positivity : 0<(2:ℕ)^P)
  have bound : ((2:ℤ)^r-A*(k:ℤ)).natAbs ≤ (2:ℕ)^r*2^P := by
    have aux : ((2:ℤ)^r-A*(k:ℤ))=(((2:ℕ)^r:ℕ):ℤ)-((A*k:ℕ):ℤ) := by push_cast;rfl
    rw [aux]
    omega
  unfold valerianBeta
  rw [Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast]
  change 2^(r+3)*_ * Q≤_
  apply (Nat.mul_le_mul (Nat.mul_le_mul_left (2^(r+3)) bound)
    (show Q≤2^P by omega)).trans
  rw [←pow_add 2 r P,←pow_add,←pow_add,←pow_mul]
  exact Nat.pow_le_pow_right (by decide : 0<2) (by omega)

#print axioms xanthium_coeff

end FiveSeedForest
