import JacarandaWindows

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem jacaranda_log (bound : 33^m*w≤33^m*m+2^23*40^m) (sp : 0<s) (large : s≤2*w) :
    18*Nat.log 2 s≤432+5*m := by
  have step : 33^m*s≤(2^24+16)*40^m := by
    have aux := Nat.mul_le_mul_left (33^m) large
    have := quinoa_charge m
    rw [mul_left_comm] at aux
    rw [add_mul]
    omega
  have rate : (40:ℕ)^18≤2^5*33^18 := by decide +kernel
  have lead : ((2:ℕ)^24+16)^18<2^433 := by decide +kernel
  have up := Nat.pow_le_pow_left rate m
  have cap : (2^Nat.log 2 s)^18*(33^m)^18<2^(433+5*m)*(33^m)^18 := by
    calc
      _ = (33^m*2^(Nat.log 2 s))^18 := by rw [mul_pow,mul_comm]
      _ ≤ ((2^24+16)*40^m)^18 := Nat.pow_le_pow_left
        ((Nat.mul_le_mul_left _ (Nat.pow_log_le_self 2 sp.ne')).trans step) _
      _ = (2^24+16)^18*(40^18)^m := by rw [mul_pow,←pow_mul 40,←pow_mul 40,mul_comm m 18]
      _ ≤ (2^24+16)^18*(2^5*33^18)^m := Nat.mul_le_mul_left _ up
      _ < 2^433*(2^5*33^18)^m := Nat.mul_lt_mul_of_pos_right lead (by positivity)
      _ = _ := by
        rw [mul_pow (2^5),←pow_mul 2 5,←mul_assoc,←pow_add,
          ←pow_mul 33,←pow_mul 33,mul_comm 18 m]
  have aux := lt_of_mul_lt_mul_right cap (Nat.zero_le _)
  rw [←pow_mul,mul_comm _ 18] at aux
  have := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp aux
  omega

#print axioms jacaranda_log

end FiveSeedForest
