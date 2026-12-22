import LantanaBand

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem lantana_shift (H : LantanaBand d j a D k q)
    (form : q=1+2^m*(2^v+1)^2) (scale : k=m+2*v)
    (vp : 1≤v) (va : v≤a) : v%4=1 := by
  have pw : 2^k=2^m*(2^v)^2 := by rw [scale,mul_comm 2 v,pow_add,pow_mul]
  have lo := H.above
  have hi := H.below
  rw [form,pw] at lo hi
  have lower : 2^v*2^a+2^a≤2^v*D := by
    by_contra! no
    have comp := Nat.mul_le_mul_left (2^m) (Nat.pow_le_pow_left no.le 2)
    nlinarith only [comp,lo]
  have upper : 2^v*D<2^v*2^a+2*2^a := by
    by_contra! no
    have comp := Nat.mul_le_mul_left (2^m) (Nat.pow_le_pow_left no 2)
    have less : 1+2^m*(2^v+1)^2≤2^m*(2^v+2)^2 := by
      nlinarith only [show 1≤2^m from (show 0<2^m by positivity),Nat.zero_le (2^m*2^v)]
    nlinarith only [comp,hi,Nat.mul_le_mul_right ((2^a)^2) less]
  exact lantana_parent H.legal H.pos H.sum H.room vp va lower upper

theorem lantana_scale (ap : 0<A) (cp : 0<C)
    (scale : M*X^2=A*2^k) (eq : A*q=M*D^2+(C+q*D)) (err : C+q*D<A) :
    2^k*D^2<q*X^2 ∧ q*X^2<2^k*D^2+X^2 := by
  have xp : 0<X := by
    by_contra! no
    have p : 0<A*2^k := by positivity
    rw [show X=0 by omega] at scale
    simp at scale
    omega
  have exactEq : A*(q*X^2)=A*(2^k*D^2)+(C+q*D)*X^2 := by
    rw [←mul_assoc,eq,add_mul,←mul_assoc A,←scale]
    ring
  have pp : 0<(C+q*D)*X^2 := by positivity
  have small := Nat.mul_lt_mul_of_pos_right err (by positivity : 0<X^2)
  constructor
  · apply lt_of_mul_lt_mul_left _ ap.le;omega
  apply lt_of_mul_lt_mul_left _ ap.le
  rw [mul_add]
  omega

#print axioms lantana_shift
#print axioms lantana_scale

end FiveSeedForest
