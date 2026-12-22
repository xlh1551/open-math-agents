import LarkspurLimit

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {Q : ℕ} {P X Y α β c : ℤ}

theorem marigold_width (H : GingerRecord e d j h u g m q k)
    (rp : 16≤R) (qr : 4*Q<R) (time : w=Nat.log 2 e/2)
    (large : 2^(16*R)≤Nat.log 2 e) :
    8*Q≤e ∧ (2*Q)*w≤j := by
  have gt := (Nat.lt_two_pow_self (n:=16*R)).trans_le large
  have ep : e≠0 := by have := H.witness.lower.split; have := H.far;omega
  have s2 := (valerian_growth (by omega : 4≤Nat.log 2 e)).trans (Nat.pow_log_le_self 2 ep)
  have step := Nat.mul_le_mul_right (Nat.log 2 e) (show 16*Q+1≤Nat.log 2 e by omega)
  have sw := Nat.mul_le_mul_left (2*Q) (show w≤Nat.log 2 e by omega)
  have ha := H.witness.lower.ha
  have grade := H.grade
  have cap := H.cap
  have se := (Nat.le_self_pow (by decide : 2≠0) (Nat.log 2 e)).trans s2
  constructor
  · omega
  nlinarith only [step,sw,ha,grade,cap,s2]

theorem marigold_room (rp : 16≤R) (large : 2^(16*R)≤s)
    (pr : P.natAbs≤R) (sc : u=t+2*w) (time : w=s/2) (tiny : 2^t≤4*R) :
    3*u+8*Nat.log 2 P.natAbs+21≤4*s := by
  have gt := (Nat.lt_two_pow_self (n:=16*R)).trans_le large
  have bound := (Nat.pow_le_pow_iff_right (by decide : 1<(2:ℕ))).mp
    (tiny.trans (by have := vervain_growth (by omega : 5≤R);omega : 4*R≤2^R))
  have := Nat.log_le_self 2 P.natAbs
  omega

#print axioms marigold_width
#print axioms marigold_room

end FiveSeedForest
