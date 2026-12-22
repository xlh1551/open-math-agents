import XeranthemumScale

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem xer_log (big : 524599≤e)
    (bound : e^2<288*2^r*H^2) (cap : 9*H^2<4*e*g) :
    Nat.log 2 e≤r+Nat.log 2 g+7 := by
  have lt : e<2^(r+7)*g := by
    rw [pow_add]
    suffices mul : e*e<e*(2^r*2^7*g) from Nat.lt_of_mul_lt_mul_left mul
    norm_num
    nlinarith only [bound,Nat.mul_le_mul_left (2^r) cap.le]
  have next : g<2^(Nat.log 2 g+1) := Nat.lt_pow_succ_log_self (by decide) _
  have hit := lt.trans (Nat.mul_lt_mul_of_pos_left next (by positivity : 0<2^(r+7)))
  rw [←pow_add] at hit
  have := Nat.log_lt_of_lt_pow (by omega : e≠0) hit
  omega

#print axioms xer_log

end FiveSeedForest
