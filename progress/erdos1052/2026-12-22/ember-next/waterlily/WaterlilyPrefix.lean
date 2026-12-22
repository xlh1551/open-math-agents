import WaterlilyLocate

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem waterlily_floor (zp : 0<z) (sum : d+D=B*z) (lo : L*z<D) (hi : D<(L+1)*z) :
    (d-1)/z+L+1=B := by
  have dn := Nat.div_mul_le_self (d-1) z
  have up : d-1<((d-1)/z+1)*z := (Nat.div_lt_iff_lt_mul zp).mp (by omega)
  rw [add_mul,one_mul] at up hi
  have dp : 0<d := by
    by_contra! no
    have b1 := Nat.lt_of_mul_lt_mul_right (show L*z<B*z by omega)
    have := Nat.mul_le_mul_right z (show L+1≤B from b1)
    rw [add_mul,one_mul] at this
    omega
  have a1 : (d-1)/z+L<B := by
    apply lt_of_mul_lt_mul_right _ (Nat.zero_le z)
    rw [add_mul]
    omega
  have a2 : B<(d-1)/z+L+2 := by
    apply lt_of_mul_lt_mul_right _ (Nat.zero_le z)
    rw [add_mul,add_mul]
    omega
  omega

theorem waterlily_prefix (hj : h≤j) (sum : d+D=2^j) (room : v≤j-h)
    (lo : L*2^(j-h)<2^v*D) (hi : 2^v*D<(L+1)*2^(j-h)) :
    (d-1)/2^(j-h-v)+L+1=2^h*2^v := by
  have eq : 2^(j-h)=2^v*2^(j-h-v) := by rw [←pow_add,Nat.add_sub_of_le room]
  rw [eq,mul_left_comm L] at lo
  rw [eq,mul_left_comm (L+1)] at hi
  apply waterlily_floor (D:=D) (by positivity) _ (Nat.lt_of_mul_lt_mul_left lo)
    (Nat.lt_of_mul_lt_mul_left hi)
  rw [sum,mul_assoc,←eq,←pow_add,Nat.add_sub_of_le hj]

#print axioms waterlily_floor
#print axioms waterlily_prefix

end FiveSeedForest
