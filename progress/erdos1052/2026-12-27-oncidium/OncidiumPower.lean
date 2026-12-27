import OncidiumSet

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem onc_card (T U : ℕ) :
    (oncSet T U).card≤2^(31+(5*((T+U-12)/2)+17)/18) := by
  let L := (T+U-12)/2
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0<33^L)
  apply (onc_count T U).trans
  apply (Nat.mul_le_mul_left (2^31) (mhn_scale L)).trans
  rw [mul_left_comm,pow_add]

theorem onc_scale (L : ℕ) :
    (40^L)^36≤(33^L)^36*2^(10*L) := by
  calc
    _ = (40^36)^L := by rw [←pow_mul,mul_comm,pow_mul]
    _ ≤ (33^36*2^10)^L := Nat.pow_le_pow_left (by decide) _
    _ = _ := by rw [mul_pow,←pow_mul,←pow_mul,←pow_mul,mul_comm 36]

theorem onc_weighted_power (bd : 33^L*x≤2^31*40^L) :
    x^36≤2^(1116+10*L) := by
  have step := Nat.pow_le_pow_left bd 36
  rw [mul_pow,mul_pow] at step
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0<(33^L)^36)
  apply step.trans
  apply (Nat.mul_le_mul_left _ (onc_scale L)).trans
  rw [mul_left_comm,←pow_mul,pow_add]
  exact le_rfl

theorem onc_power (pos : 0<N) (U : ℕ) :
    (oncSet (Nat.log 2 N) U).card^36≤2^(1056+5*U)*N^5 := by
  by_cases small : Nat.log 2 N+U<12
  · rw [onc_empty small,zero_pow (by decide : 36≠0)]
    exact Nat.zero_le _
  apply (onc_weighted_power (onc_count _ _)).trans
  calc
    _ ≤ 2^(1056+5*U+Nat.log 2 N*5) := Nat.pow_le_pow_right (by decide) (by omega)
    _ = 2^(1056+5*U)*(2^(Nat.log 2 N))^5 := by rw [pow_add,pow_mul]
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.pow_log_le_self 2 pos.ne') _)

#print axioms onc_card
#print axioms onc_scale
#print axioms onc_weighted_power
#print axioms onc_power

end FiveSeedForest
