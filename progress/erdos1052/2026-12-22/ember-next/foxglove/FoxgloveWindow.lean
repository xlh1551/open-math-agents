import FoxgloveOffset

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {R : ℤ}

theorem fox_window (time : 2*t=u+1) (ep : 0<e)
    (room : u+16+2*k≤Nat.log 2 e) (sm : |R| < 2^(9+k)) :
    (2:ℤ)^u+(1-2^t*R)^2≤8*e := by
  have le : 2≤2^t := Nat.pow_le_pow_right (by decide : 0<2) (show 1≤t by omega)
  have aux := eust_scale time le (M:=R.natAbs) (by rw [Int.natCast_natAbs])
  rw [Int.natCast_natAbs] at aux
  have bd : (2:ℤ)^2+2*(2*|R|+1)^2≤8*((2:ℤ)^(9+k))^2 := by
    have line := pow_le_pow_left₀ (by positivity : (0:ℤ)≤2*|R|+1)
      (show 2*|R|+1≤2*(2:ℤ)^(9+k)-1 by omega) 2
    have p : (1:ℤ)≤2^(9+k) := one_le_pow₀ (by decide)
    nlinarith only [line,p]
  have size : (2:ℤ)^(u+16+2*k)≤e := by
    exact_mod_cast (Nat.pow_le_pow_right (by decide : 0<2) room).trans (Nat.pow_log_le_self 2 ep.ne')
  have id : (2:ℤ)^u*(8*((2:ℤ)^(9+k))^2)=32*2^(u+16+2*k) := by
    rw [←pow_mul,show (9+k)*2=18+2*k by omega,pow_add 2 18,pow_add 2 (u+16),pow_add 2 u]
    ring
  have lim := mul_le_mul_of_nonneg_left bd (by positivity : (0:ℤ)≤2^u)
  rw [id] at lim
  norm_num at aux
  linarith only [lim,aux,size]

theorem fox_caps (sm : |R| < 2^(9+k)) (ou : u%2=1) (og : g%2=1)
    (ub : (6:ℤ)*2^u<11*R^2) (gb : (2:ℤ)^g<128*R^6) :
    u≤17+2*k ∧ g≤59+6*k := by
  rw [←sq_abs R] at ub
  rw [←show |R|^6=R^6 by rw [show (6:ℕ)=2*3 by decide,pow_mul,pow_mul,sq_abs]] at gb
  have up := pow_le_pow_left₀ (abs_nonneg _) sm.le 2
  have hi := pow_le_pow_left₀ (abs_nonneg _) sm.le 6
  have lo : (2:ℤ)^u<2^(19+2*k) := by
    rw [show 19+2*k=(9+k)*2+1 by omega,pow_succ,pow_mul]
    linarith only [ub,up,sq_nonneg ((2:ℤ)^(9+k))]
  have high : (2:ℤ)^g<2^(61+6*k) := by
    rw [show 61+6*k=(9+k)*6+7 by omega,pow_add,pow_mul]
    linarith only [gb,hi]
  have low := (pow_lt_pow_iff_right₀ (by decide : (1:ℤ)<2)).mp lo
  have top := (pow_lt_pow_iff_right₀ (by decide : (1:ℤ)<2)).mp high
  omega

#print axioms fox_window
#print axioms fox_caps

end FiveSeedForest
