import AraliaCount

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem aralia_scale (bounds : YarrowRange e j h u s)
    (gap : u^2<(2*e-u)*(s-10)) (jl : l=j-h+1) (jf : j+f=u+2*l)
    (raw : l≤2*f+3+(f+3)*r+2*r^2) :
    e<32*s*r^2 := by
  obtain ⟨split,ha,fail,low,narrow,large,scale,log,ht⟩ := bounds
  have fv : 2*f+12≤u+s := by omega
  have linear : e+34≤6*u+4*s+2*(u+s)*r+8*r^2 := by
    nlinarith only [Nat.mul_le_mul_right r fv,fv,raw,show e≤4*l+2*u+2 by omega,Nat.zero_le r]
  by_contra! no
  have prod : 4*u*r<e := by
    by_contra! high
    have bound := gap.trans_le (Nat.mul_le_mul (Nat.sub_le (2*e) u) (Nat.sub_le s 10))
    have rp : 0<r := by by_contra! h';rw [show r=0 by omega,mul_zero] at high;omega
    nlinarith only [Nat.mul_lt_mul_of_pos_right bound (show 0<r^2 by positivity),
      Nat.mul_le_mul_left e no,Nat.pow_le_pow_left high 2]
  have on : 32*s*r≤e := by
    apply le_trans _ no
    apply Nat.mul_le_mul_left
    exact Nat.le_self_pow (by decide : 2≠0) _
  have sqr := (Nat.mul_le_mul_right (r^2) (Nat.mul_le_mul_left 32 log)).trans no
  have sc : 2048*s≤e+20480 := by omega
  nlinarith only [on,sqr,prod,linear,sc,large,narrow,log]

#print axioms aralia_scale

end FiveSeedForest
