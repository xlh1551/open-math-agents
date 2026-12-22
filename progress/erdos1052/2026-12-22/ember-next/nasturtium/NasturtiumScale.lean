import NasturtiumPrefix

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem nast_scale (size : A≤2^p) (upper : q<2^m) (ap : 0<A)
    (eq : A*q+1=a*2^n) (le : w≤n) (scale : 2*m=2*n+t+g) (gap : 3≤g) :
    a≤2^(p+m-w) ∧ 8*(2^t*A^2)≤(2^(p+m-w))^2 := by
  constructor
  · have room : a*2^n≤2^(p+m) := by
      rw [←eq,pow_add]
      exact (Nat.mul_lt_mul_of_pos_left upper ap).trans_le (Nat.mul_le_mul_right _ size)
    apply Nat.le_of_mul_le_mul_right _ (by positivity : 0<2^n)
    rw [←pow_add]
    exact room.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have cmp := Nat.mul_le_mul_left 8 (Nat.mul_le_mul_left (2^t) (Nat.pow_le_pow_left size 2))
  apply cmp.trans
  rw [show 8=2^3 by decide,←pow_mul,←pow_mul,←pow_add,←pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem nast_coeff (large : 0<L) (size : a≤L) (low : 8*c≤L^2) :
    a^2+c<2*L^2 ∧ a^3+3*a*c<2*L^3 := by
  have pos : 0<L^2 := by positivity
  have sq := Nat.pow_le_pow_left size 2
  have cube := Nat.pow_le_pow_left size 3
  have cap := Nat.mul_le_mul_left L low
  have cmp := Nat.mul_le_mul_right c size
  exact ⟨by omega,by nlinarith only [cube,cap,cmp,show 0<L^3 by positivity]⟩

theorem nast_fit (size : A≤2^p) (cap : F<2*(2^(p+m-w))^i)
    (deep : p+1+(p+m-w)*i≤n) : A*F<2^n := by
  have cmp := (Nat.mul_le_mul_right F size).trans_lt
    (Nat.mul_lt_mul_of_pos_left cap (by positivity))
  rw [←pow_mul,←mul_assoc,←pow_succ,←pow_add] at cmp
  exact cmp.trans_le (Nat.pow_le_pow_right (by decide) deep)

#print axioms nast_scale
#print axioms nast_coeff
#print axioms nast_fit

end FiveSeedForest
