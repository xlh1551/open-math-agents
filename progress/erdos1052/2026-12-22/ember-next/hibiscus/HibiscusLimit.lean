import HibiscusBand

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem hibiscus_limit {T : ℕ} (ap : 0<a) (near : 2*r≤a)
    (loss : 2*T*(5*a+r)≤a*(3*a-r)+2*(5*a+r)) (lower : 4*a≤2*r+13*T+1) :
    a≤308 := by
  have sub : a*(3*a-r)+a*r=a*(3*a) := by rw [←mul_add,Nat.sub_add_cancel (by omega)]
  have upper : a^2+a*r≤4*r^2+28*(5*a+r) := by
    nlinarith only [Nat.mul_le_mul_right (2*(5*a+r)) lower,loss,sub]
  have cmp : a^2≤308*a := by
    nlinarith only [upper,near,Nat.mul_le_mul_right (a+4*r) near]
  rw [sq] at cmp
  exact Nat.le_of_mul_le_mul_right cmp ap

#print axioms hibiscus_limit

end FiveSeedForest
