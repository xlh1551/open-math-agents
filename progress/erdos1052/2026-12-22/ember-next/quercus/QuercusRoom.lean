import QuercusWindows

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {Q : ℕ} {P X α β : ℤ} {S : ℕ → Finset ℕ}

theorem quercus_fit (large : 16*a+40≤s) (rt : R<2^a) : 2*R*s≤2^s := by
  have sq := valerian_growth (by omega : 4≤s)
  have le := Nat.pow_le_pow_right (by decide : 0<2) (show s≤(s-(a+1))*2 by omega)
  rw [pow_mul] at le
  have bd : s≤2^(s-(a+1)) := by
    by_contra! h
    have gt := Nat.pow_lt_pow_left h (by decide : 2≠0)
    exact gt.not_ge (sq.trans le)
  apply (Nat.mul_le_mul (Nat.mul_le_mul_left 2 rt.le) bd).trans
  rw [←pow_succ',←pow_add,Nat.add_sub_of_le (by omega)]

theorem quercus_width (H : GingerRecord e d j h u g m q k)
    (qr : 4*Q<R) (rt : R<2^a) (time : w=Nat.log 2 e/2)
    (large : 16*a+40≤Nat.log 2 e) : 2*Q*w≤j := by
  have ep : e≠0 := by have := H.witness.lower.split;have := H.far;omega
  have cap := (quercus_fit large rt).trans (Nat.pow_log_le_self 2 ep)
  have ha := H.witness.lower.ha
  have grade := H.grade
  have lo := H.cap
  have aa := Nat.mul_le_mul_left (Nat.log 2 e) (show 4*Q+1≤R by omega)
  have sw := Nat.mul_le_mul_left (2*Q) (show 2*w≤Nat.log 2 e by omega)
  nlinarith only [aa,sw,ha,grade,lo,cap]

theorem quercus_unit (pr : P.natAbs≤R) (rt : R<2^a) (ap : 5≤a)
    (large : 16*a+40≤s) (sc : u=t+2*w) (time : w=s/2) (tiny : 2^t≤4*R) :
    3*u+8*Nat.log 2 P.natAbs+21≤4*s := by
  have log : Nat.log 2 P.natAbs<a := by
    by_cases nz : P.natAbs=0
    · rw [nz,Nat.log_zero_right];omega
    exact Nat.log_lt_of_lt_pow nz (pr.trans_lt rt)
  have bound := (Nat.pow_lt_pow_iff_right (by decide : 1<(2:ℕ))).mp
    (show 2^t<2^(2+a) by rw [pow_add];omega)
  omega

#print axioms quercus_fit
#print axioms quercus_width
#print axioms quercus_unit

end FiveSeedForest
