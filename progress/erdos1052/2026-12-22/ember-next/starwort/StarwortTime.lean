import SpireaLower

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {Q : ℕ} {P α δ : ℤ} {S : ℕ → Finset ℕ}

theorem starwort_time (time : s=2*w/H) : H*(s/2)≤w := by
  have bd := Nat.div_mul_le_self (2*w) H
  rw [←time] at bd
  have le := Nat.mul_le_mul_left H (show 2*(s/2)≤s by omega)
  nlinarith only [le,bd]

theorem starwort_fit (split : e=2*j+u) (near : 146*u<e) (area : 2*u^2<(3*e+u)*g)
    (sp : u=2*w+t) (high : H=2*(g+t+1)) (budget : H*l≤w) :
    2*l*w≤j := by
  have gp : 0<g := by by_contra! no;rw [show g=0 by omega,mul_zero] at area;omega
  have low : 2*g*l≤w :=
    (Nat.mul_le_mul_right l (show 2*g≤H by omega)).trans budget
  have cost := Nat.mul_le_mul_right w low
  have le := Nat.pow_le_pow_left (show 2*w≤u by omega) 2
  have fit := Nat.mul_le_mul_right g (show 3*e+u≤8*j by omega)
  apply le_of_mul_le_mul_right _ gp
  nlinarith only [cost,le,fit,area]

theorem starwort_divide (hp : 2≤H) (time : s=2*w/H)
    (cap : 2*w≤l*(34*(a*H)+2*C)) : s≤l*(34*a+2*C) := by
  have bd := Nat.div_mul_le_self (2*w) H
  rw [←time] at bd
  apply le_of_mul_le_mul_right _ (show 0<H by omega)
  apply (bd.trans cap).trans
  rw [mul_assoc l]
  exact Nat.mul_le_mul_left l (by nlinarith only [Nat.le_mul_of_pos_right C (show 0<H by omega)])

#print axioms starwort_time
#print axioms starwort_fit
#print axioms starwort_divide

end FiveSeedForest
