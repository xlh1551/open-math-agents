import ImpatiensCrt

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem imp_jump (base : 2^s<4*p^2) (bp : 0<B) (margin : 4*B^2*2^b≤A^2)
    (jump : A*p≤B*2^v) : s+b+1≤2*v := by
  have comp : B^2*2^(s+b)<B^2*2^(2*v) := by
    calc
      _ = B^2*2^b*2^s := by rw [pow_add];ring
      _ < B^2*2^b*(4*p^2) := Nat.mul_lt_mul_of_pos_left base (by positivity)
      _ = 4*B^2*2^b*p^2 := by ring
      _ ≤ A^2*p^2 := Nat.mul_le_mul_right _ margin
      _ = (A*p)^2 := by rw [mul_pow]
      _ ≤ (B*2^v)^2 := Nat.pow_le_pow_left jump 2
      _ = _ := by rw [mul_pow,←pow_mul,mul_comm v 2]
  exact (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp (Nat.lt_of_mul_lt_mul_left comp)

theorem imp_actual (base : 2^s<4*p^2) (margin : 4*2^b≤(8*c)^2)
    (jump : 8*(c*p)<q) (top : q<2^m) (scale : 2*m=u+g) : s+b+1≤u+g := by
  have le : 8*c*p≤1*2^m := by rw [mul_assoc,one_mul];omega
  rw [←scale]
  exact imp_jump base (by decide : 0<1) (by simpa using margin) le

#print axioms imp_jump
#print axioms imp_actual

end FiveSeedForest
