import QuercusFourth

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {Q : ℕ} {P X α β : ℤ} {S : ℕ → Finset ℕ}

theorem quercus_weight {K : ℕ} (step : 33^m*s≤K*40^m) (sp : 0<s)
    (factor : K^18<2^(B+1)) : 18*Nat.log 2 s≤B+5*m := by
  have rate : (40:ℕ)^18≤2^5*33^18 := by decide +kernel
  have cap : (2^Nat.log 2 s)^18*(33^m)^18<2^(B+1+5*m)*(33^m)^18 := by
    calc
      _ = (33^m*2^(Nat.log 2 s))^18 := by rw [mul_pow,mul_comm]
      _ ≤ (K*40^m)^18 := Nat.pow_le_pow_left
        ((Nat.mul_le_mul_left _ (Nat.pow_log_le_self 2 sp.ne')).trans step) _
      _ = K^18*(40^18)^m := by rw [mul_pow,←pow_mul 40,←pow_mul 40,mul_comm m 18]
      _ < 2^(B+1)*(40^18)^m := Nat.mul_lt_mul_of_pos_right factor (by positivity)
      _ ≤ 2^(B+1)*(2^5*33^18)^m := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left rate _)
      _ = _ := by
        rw [mul_pow (2^5),←pow_mul 2 5,←mul_assoc,←pow_add,
          ←pow_mul 33,←pow_mul 33,mul_comm 18 m]
  have aux := lt_of_mul_lt_mul_right cap (Nat.zero_le _)
  rw [←pow_mul,mul_comm _ 18] at aux
  have := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp aux
  omega

theorem quercus_promote (h : m≤n) :
    33^n*(quillSamples m).card≤2^23*40^n := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [pow_add,pow_add,mul_right_comm _ (33^k),←mul_assoc]
  exact Nat.mul_le_mul (quill_samples m) (Nat.pow_le_pow_left (by decide) k)

theorem quercus_sum (ma : m≤n) (an : a≤n) :
    33^n*(34*a+2*(quillSamples m).card)≤(2^24+272)*40^n := by
  have ca := (Nat.mul_le_mul_left (33^n) an).trans (quinoa_charge n)
  have qs := quercus_promote ma
  rw [mul_add,mul_left_comm (33^n) 34,mul_left_comm (33^n) 2]
  omega

#print axioms quercus_weight
#print axioms quercus_promote
#print axioms quercus_sum

end FiveSeedForest
