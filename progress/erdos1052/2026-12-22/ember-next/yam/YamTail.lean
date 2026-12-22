import YamOdd

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {W : ℕ}

theorem yam_tail (legal : Ivy p) (sum : p+1=4*W*Y+z^2)
    (av : 2^v=16*b) (ot : t%2=1) (zv : z=1+2^v*t) (wv : W=2^v*(8*k)) :
    t%8=7 := by
  let y := t+8*(b*t^2+2*k*Y)
  have high : p=2^v*(2*y) := by
    apply Nat.add_right_cancel (show _ + 1 = _ + 1 from ?_)
    rw [sum,wv,zv,av]
    unfold y
    ring
  have iy := lantana_cut legal (i:=v) (v:=y)
    (by rw [high,Nat.mul_div_cancel_left _ (by positivity)])
  have odd : y%2=1 := by unfold y;omega
  have := yam_odd iy odd
  unfold y at this
  omega

theorem yam_divide (ap : 0<A) (id : x+1=A*n) : x/A+1=n := by
  have np : 0<n := by
    by_contra! neg
    rw [show n=0 by omega,mul_zero] at id
    omega
  have split : x=A-1+A*(n-1) := by
    rw [Nat.mul_sub,mul_one]
    have := Nat.le_mul_of_pos_right A np
    omega
  rw [split,Nat.add_mul_div_left _ _ ap,Nat.div_eq_of_lt (by omega : A-1<A)]
  omega

#print axioms yam_tail
#print axioms yam_divide

end FiveSeedForest
