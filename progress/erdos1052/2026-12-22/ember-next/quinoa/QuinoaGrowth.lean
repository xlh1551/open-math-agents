import QuinoaPrime

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {Q : ℕ}

theorem quinoa_charge (m : ℕ) : 33^m*m≤8*40^m := by
  induction m with
  | zero => decide
  | succ m ih =>
    have := Nat.pow_le_pow_left (by decide : 33≤40) m
    rw [pow_succ 33,pow_succ 40,mul_add,mul_one,mul_right_comm (33^m)]
    omega

theorem quinoa_power (step : 33^m*s≤2^25*40^m) (sp : 0<s) :
    18*Nat.log 2 s≤450+5*m := by
  have rate : (40:ℕ)^18≤2^5*33^18 := by decide +kernel
  have up := Nat.pow_le_pow_left rate m
  have cap : (2^Nat.log 2 s)^18*(33^m)^18≤2^(450+5*m)*(33^m)^18 := by
    calc
      _ = (33^m*2^(Nat.log 2 s))^18 := by rw [mul_pow,mul_comm]
      _ ≤ (2^25*40^m)^18 := Nat.pow_le_pow_left
        ((Nat.mul_le_mul_left _ (Nat.pow_log_le_self 2 sp.ne')).trans step) _
      _ = (2^25)^18*(40^18)^m := by rw [mul_pow,←pow_mul 40,←pow_mul 40,mul_comm m 18]
      _ ≤ (2^25)^18*(2^5*33^18)^m := Nat.mul_le_mul_left _ up
      _ = _ := by
        rw [mul_pow (2^5),←pow_mul 2 25,←pow_mul 2 5,←mul_assoc,←pow_add,
          ←pow_mul 33,←pow_mul 33,mul_comm 18 m]
  have aux := Nat.le_of_mul_le_mul_right cap (by positivity)
  rw [←pow_mul,mul_comm _ 18] at aux
  exact (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp aux

theorem quinoa_log (bound : 33^m*w≤33^m*m+2^23*40^m) (sp : 0<s) (large : s≤2*w) :
    18*Nat.log 2 s≤450+5*m := by
  apply quinoa_power _ sp
  have aux := Nat.mul_le_mul_left (33^m) large
  have := quinoa_charge m
  rw [mul_left_comm] at aux
  omega

#print axioms quinoa_charge
#print axioms quinoa_power
#print axioms quinoa_log

end FiveSeedForest
