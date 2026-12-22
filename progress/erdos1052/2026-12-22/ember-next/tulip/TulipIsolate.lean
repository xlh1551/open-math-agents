import TulipFifteen

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem tulip_isolate (legal : Ivy B) (odd : Odd u) (fz : 15∣z)
    (eq : B+(t+z^3) ≡ 2^l [MOD 2*2^l])
    (md : 2^(3*l)*t ≡ 2^u [MOD 15]) : 2^l≤t+z^3 := by
  by_contra! small
  have pos : 0<t+z^3 := by
    by_contra! bad
    have tz : t=0 := by omega
    have aux := md.of_dvd (by decide : 3∣15)
    rw [tz,mul_zero] at aux
    unfold Nat.ModEq at aux
    rw [sweetpea_two odd] at aux
    omega
  have hit : B ≡ 2^l-(t+z^3) [MOD 2^(l+1)] := by
    rw [pow_succ' 2 l]
    apply Nat.ModEq.add_right_cancel' (t+z^3)
    rwa [Nat.sub_add_cancel small.le]
  have dz : 3∣z^3 := (show 3∣z by omega).trans (dvd_pow_self _ (by decide))
  have cut := spirea_isolate legal hit (by rw [pow_succ' 2 l];omega)
  have tm : t ≡ 2^l [MOD 3] := by unfold Nat.ModEq;omega
  have step := (tm.symm.mul_left (2^(3*l))).trans (md.of_dvd (by decide : 3∣15))
  rw [←pow_add,show 3*l+l=4*l by omega,pow_mul] at step
  have one := (show 2^4 ≡ 1 [MOD 3] by decide).pow l
  rw [one_pow] at one
  have no := one.symm.trans step
  unfold Nat.ModEq at no
  rw [sweetpea_two odd] at no
  omega

#print axioms tulip_isolate

end FiveSeedForest
