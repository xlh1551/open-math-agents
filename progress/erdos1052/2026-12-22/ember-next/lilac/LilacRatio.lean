import LilacCarry

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {W : ℕ}

theorem lilac_loss (cp : 0<c) (np : 0<N) (nc : N*c=2*W) (sm : z^2≤W)
    (zn : z<N) (far : 2*N*(T+1)<z^2) : 2*c*z*(T+1)<c*W := by
  have wp : 0<W := by have := Nat.mul_pos np cp;omega
  have hz : 0<z := by by_contra! no;rw [show z=0 by omega] at far;norm_num at far
  apply Nat.lt_of_mul_lt_mul_left (a:=N)
  calc
    N*(2*c*z*(T+1)) = 2*N*(T+1)*(c*z) := by ring
    _ < z^2*(c*z) := Nat.mul_lt_mul_of_pos_right far (by positivity)
    _ ≤ W*(c*z) := Nat.mul_le_mul_right _ sm
    _ < W*(c*N) := Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left zn cp) wp
    _ = N*(c*W) := by ring

theorem lilac_ratio (cp : 0<c) (np : 0<N) (nc : N*c=2*W) (sm : z^2≤W)
    (zn : z<N) (defM : M=c*(2*W+z)) (large : 2*W*c≤a)
    (br : a+1+T=M) (left : T*(M+a+1)<c^2*z^2)
    (right : c^2*z^2<(T+1)*(M+a)) :
    4*N*T<2*z^2 ∧ 2*z^2<4*N*T+5*N := by
  have nc2 : N*c^2=2*W*c := by rw [sq,←mul_assoc,nc]
  have bound : M=N*c^2+c*z := by rw [nc2,defM,mul_add];ring
  constructor
  · have ha : 2*(N*c^2)≤M+a+1 := by omega
    have lt := (Nat.mul_le_mul_left T ha).trans_lt left
    apply Nat.lt_of_mul_lt_mul_left (a:=c^2)
    nlinarith only [lt]
  by_cases far : 2*N*(T+1)<z^2
  · have loss := lilac_loss cp np nc sm zn far
    have mx := right.trans_le (Nat.mul_le_mul_left _ (by omega : M+a≤2*(N*c^2+c*z)))
    apply Nat.lt_of_mul_lt_mul_left (a:=c^2)
    nlinarith only [mx,loss,nc2]
  nlinarith only [le_of_not_gt far,np]

#print axioms lilac_loss
#print axioms lilac_ratio

end FiveSeedForest
