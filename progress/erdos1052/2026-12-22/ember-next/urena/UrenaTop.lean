import UrenaData

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {P W : ℕ}

theorem urena_above (H : Urena D X w q P M E) (rp : 0<R)
    (lo : A*X≤R*D) : A^2*2^w<R^2*q := by
  have sq := Nat.mul_le_mul_left M (Nat.pow_le_pow_left lo 2)
  have ax := congrArg (A^2*·) H.ax
  have eq := congrArg (R^2*·) H.id
  have ep := H.ep
  have pos : 0<R^2*E := by positivity
  apply Nat.lt_of_mul_lt_mul_left (a:=P)
  nlinarith only [sq,ax,eq,pos]

theorem urena_linear (am : A+1=2*R) (gt : A^2*W<R^2*q)
    (lt : q<4*W) : R*(4*W-q)<4*W := by
  have eq : A^2*W+4*R*W=4*R^2*W+W := by
    nlinarith only [congrArg (fun x : ℕ => x^2*W) am,congrArg (·*W) am]
  have val := congrArg (R^2*·) (Nat.sub_add_cancel lt.le)
  apply Nat.lt_of_mul_lt_mul_left (a:=R)
  nlinarith only [eq,gt,val,Nat.zero_le W]

theorem urena_width (H : Urena D X w q P M E) (am : A+1=2^(a+1))
    (lo : A*X≤2^a*D) (lt : q<4*2^w) (top : 4*2^w<(4*2^w-q)^2) :
    2*a<w+2 := by
  rw [pow_succ'] at am
  have gap := urena_linear am (urena_above H (by positivity) lo) lt
  have sq := Nat.pow_lt_pow_left gap (by decide : 2≠0)
  rw [mul_pow] at sq
  have b := Nat.mul_le_mul_left ((2^a)^2) top.le
  have bound : (2^a)^2<4*2^w := by
    apply Nat.lt_of_mul_lt_mul_left (a:=4*2^w)
    nlinarith only [sq,b]
  apply (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp
  rw [mul_comm 2 a,pow_mul,pow_add,mul_comm (2^w)]
  exact bound

#print axioms urena_above
#print axioms urena_linear
#print axioms urena_width

end FiveSeedForest
