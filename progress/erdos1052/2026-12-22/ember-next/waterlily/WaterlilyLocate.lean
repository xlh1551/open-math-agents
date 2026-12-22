import VeronicaHeight

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {W : ℕ}

theorem waterlily_locate (ap : 0<A)
    (balance : M*X^2=A*W) (id : A*q=M*D^2+T)
    (err : R^2*T<A) (lo : L^2*W<R^2*q) (hi : R^2*q<(L+1)^2*W) :
    L*X<R*D ∧ R*D<(L+1)*X := by
  have scale (k : ℕ) : M*(k*X)^2=A*(k^2*W) := by
    rw [mul_pow,mul_left_comm,balance];ring
  have val : M*(R*D)^2+R^2*T=A*(R^2*q) := by
    rw [mul_left_comm A,id];ring
  have left := Nat.mul_le_mul_left A (show L^2*W+1≤R^2*q from lo)
  rw [mul_add,mul_one,←scale,←val] at left
  have right := Nat.mul_lt_mul_of_pos_left hi ap
  rw [←scale,←val] at right
  constructor
  · exact (Nat.pow_lt_pow_iff_left (by decide : (2:ℕ)≠0)).mp
      (Nat.lt_of_mul_lt_mul_left (show M*(L*X)^2<M*(R*D)^2 by omega))
  exact (Nat.pow_lt_pow_iff_left (by decide : (2:ℕ)≠0)).mp
    (Nat.lt_of_mul_lt_mul_left (show M*(R*D)^2<M*((L+1)*X)^2 by omega))

#print axioms waterlily_locate

end FiveSeedForest
