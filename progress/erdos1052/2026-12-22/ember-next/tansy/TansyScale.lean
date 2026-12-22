import TansyDivisor

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

def tansyRate (p : ℕ) : ℕ :=
  if 89≤p then 11 else if 13≤p then 14 else if 5≤p then 18 else 28

theorem tansy_floor (p : ℕ) : 11≤tansyRate p := by
  unfold tansyRate
  split_ifs <;> decide

theorem tansy_ratio (len : p=2*n+1) (low : 3≤p) :
    37*(9*((n+1)/2+1))≤8*tansyRate p*p := by
  unfold tansyRate
  split_ifs <;> omega


def tansyLift (p : ℕ) : ℕ := 9*((p+5)/4)*p

theorem tansy_lift_low (low : 3≤p) : 18*p≤tansyLift p ∧ 54≤tansyLift p := by
  unfold tansyLift
  have le := Nat.mul_le_mul_right p (show 18≤9*((p+5)/4) by omega)
  omega

theorem tansy_room (sw : Nat.log 2 p≤w) : 16*p^4≤1024*(2^w)^4 := by
  have step := Nat.lt_pow_succ_log_self (by decide : 1<2) p
  have lm := step.trans_le (Nat.pow_le_pow_right (by decide) (Nat.succ_le_succ sw))
  rw [pow_succ'] at lm
  have high := Nat.pow_le_pow_left lm.le 4
  rw [mul_pow] at high
  omega

theorem tansy_scale (len : p=2*n+1) (fac : e=p*v)
    (bound : 2^v≤(1024*(2^w)^4)^(9*((n+1)/2+1))) :
    e≤(10+4*w)*tansyLift p := by
  rw [show (1024:ℕ)=2^10 by decide,←pow_mul,←pow_add,←pow_mul] at bound
  have hv := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp bound
  unfold tansyLift
  rw [show (p+5)/4=(n+1)/2+1 by omega]
  exact fac.le.trans ((Nat.mul_le_mul_left p hv).trans_eq (by ring))

theorem tansy_rate (len : p=2*n+1) (low : 3≤p) (big : 16≤w) :
    (10+4*w)*tansyLift p≤tansyRate p*p^2*w := by
  unfold tansyLift
  rw [show (p+5)/4=(n+1)/2+1 by omega]
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0<8)
  calc
    _ = 8*(10+4*w)*(9*((n+1)/2+1))*p := by ring
    _ ≤ 37*w*(9*((n+1)/2+1))*p := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
    _ = w*(37*(9*((n+1)/2+1)))*p := by ring
    _ ≤ w*(8*tansyRate p*p)*p := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (tansy_ratio len low))
    _ = _ := by ring

#print axioms tansy_floor
#print axioms tansy_ratio
#print axioms tansy_lift_low
#print axioms tansy_room
#print axioms tansy_scale
#print axioms tansy_rate

end FiveSeedForest
