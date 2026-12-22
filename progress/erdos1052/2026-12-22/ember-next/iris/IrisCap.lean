import IrisPrefix

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem iris_scaled (pa : 0<A) (pb : 0<B) (px : 64≤X)
    (near : 4096*X≤A) (sum : d+D=A) (tight : 4096*D≤7697*X)
    (eq : B*D^2+1=d*q) (scale : 2*(B*X^2)^2=B*A^2) :
    4*q^2≤25*B := by
  have base : 1999*A≤2000*d := by omega
  have sqbd := Nat.pow_le_pow_left tight 2
  rw [mul_pow,mul_pow] at sqbd
  have large := Nat.pow_le_pow_left px 2
  have sq : 1000*(D^2+1)≤3532*X^2 := by omega
  have ratio : 1999*A*q≤7064*(B*X^2) := by
    nlinarith only [pb,eq,Nat.mul_le_mul_right q base,Nat.mul_le_mul_left B sq]
  have sqr := Nat.pow_le_pow_left ratio 2
  rw [mul_pow,mul_pow,mul_pow] at sqr
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0<A^2)
  nlinarith only [sqr,scale,Nat.zero_le (B*A^2)]

theorem iris_cap (H : PeonyLower e d j h u q) (edge : e+1=4*h)
    (large : 12≤h) (gap : h+6≤j) (tight : 4096*(2^j-d)≤7697*2^(j-h)) :
    4*q^2≤25*2^u := by
  have split := H.split
  apply iris_scaled (by positivity : 0<2^j) (by positivity)
    (Nat.pow_le_pow_right (by decide : 0<2) (show 6≤j-h by omega))
    _ (Nat.add_sub_of_le H.below.le) tight H.first
  · rw [mul_pow,←pow_mul,←pow_mul,←pow_mul,←pow_add,←pow_succ',←pow_mul,←pow_add]
    congr 1
    omega
  rw [show (4096:ℕ)=2^12 by decide,←pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

#print axioms iris_scaled
#print axioms iris_cap

end FiveSeedForest
