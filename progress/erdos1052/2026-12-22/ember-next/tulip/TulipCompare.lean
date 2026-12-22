import TulipParity

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem tulip_compare (top : 2^l≤t+z^3) (zt : z<2^a) (tt : t<2^c)
    (le : a≤k) (bound : c≤2*k) : l<3*k := by
  have hz := zt.trans_le (Nat.pow_le_pow_right (by decide : 0<2) le)
  have ht := tt.trans_le (Nat.pow_le_pow_right (by decide : 0<2) bound)
  rw [mul_comm 2 k,pow_mul] at ht
  have step : t+z^3<(2^k)^3 := by
    have small := Nat.mul_le_mul_left ((2^k)^2) (show z+1≤2^k by omega)
    have base := Nat.mul_le_mul_left z (Nat.pow_le_pow_left hz.le 2)
    nlinarith only [ht,small,base]
  by_contra! hi
  have := Nat.pow_le_pow_right (by decide : 0<2) hi
  rw [mul_comm 3 k,pow_mul] at this
  omega

#print axioms tulip_compare

end FiveSeedForest
