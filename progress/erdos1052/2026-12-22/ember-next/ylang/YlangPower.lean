import YlangCount

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem ylang_power (count : 33^t*L ≤ 2^(52+b)*40^t)
    (frac : 40^r ≤ 33^r*2^c) : L^r ≤ 2^((52+b)*r+c*t) := by
  have p := Nat.pow_le_pow_left count r
  have q := Nat.pow_le_pow_left frac t
  rw [mul_pow,mul_pow,←pow_mul (2:ℕ),←pow_mul (40:ℕ),←pow_mul (33:ℕ)] at p
  rw [mul_pow,←pow_mul,←pow_mul,←pow_mul,mul_comm r t] at q
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 33^(t*r))
  apply p.trans
  rw [pow_add,mul_left_comm (33^(t*r))]
  exact Nat.mul_le_mul_left _ q

theorem ylang_progression (pos : 0 < D) (E : ℕ) (wide : 3*b ≤ 2*w) :
    (ylangIndices E D b w).card^18 ≤ 2^936*(2^w)^17 := by
  have count := ylang_bound (ylang_step pos) E b w
  apply (ylang_power (r:=18) (c:=5) count (by decide)).trans
  rw [←pow_mul,←pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem ylang_divisible (pos : 0 < D) (E : ℕ) (dv : 2^b ∣ D) (wide : b ≤ 2*w) :
    (ylangIndices E D b w).card^6 ≤ 2^312*(2^w)^5 := by
  have le := (padicValNat_dvd_iff_le pos.ne').mp dv
  have count := ylang_bound (ylang_step pos) E b w
  rw [min_eq_right le] at count
  apply (Nat.pow_le_pow_iff_left (by decide : (3:ℕ) ≠ 0)).mp
  rw [←pow_mul,show 6*3=18 by decide]
  apply (ylang_power (r:=18) (c:=5) count (by decide)).trans
  rw [←pow_mul,←pow_add,←pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem ylang_fixed (pos : 0 < D) (E b w : ℕ) :
    (ylangIndices E D b w).card^18 ≤ 2^((52+b)*18)*(2^w)^5 := by
  have count := ylang_bound (ylang_step pos) E b w
  apply (ylang_power (r:=18) (c:=5) count (by decide)).trans
  rw [←pow_mul,←pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

#print axioms ylang_power
#print axioms ylang_progression
#print axioms ylang_divisible
#print axioms ylang_fixed

end FiveSeedForest
