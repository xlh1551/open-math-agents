import OrchidCount

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem orchid_growth (pos : 0<M) (eq : N=2*(Nat.log 2 M+1)) :
    2^N≤4*M^2 ∧ (N+3)^76≤2^608*M := by
  let t := Nat.log 2 M
  let b := t/76
  have low := Nat.pow_log_le_self 2 pos.ne'
  constructor
  · rw [eq,mul_comm 2,pow_mul,pow_succ' 2 (Nat.log 2 M)]
    rw [mul_pow,show (2:ℕ)^2=4 by decide]
    exact Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left low 2)
  have up : N+3≤256*2^b := by
    have := Nat.lt_two_pow_self (n:=b)
    change N=2*(t+1) at eq
    have : t<76*(b+1) := by unfold b;omega
    omega
  apply (Nat.pow_le_pow_left up 76).trans
  rw [mul_pow,←pow_mul]
  have scale : (256:ℕ)^76=2^608 := by decide
  rw [scale]
  exact Nat.mul_le_mul_left _ ((Nat.pow_le_pow_right (by decide : 0<2)
    (show b*76≤t by unfold b;omega)).trans low)

theorem orchid_power (n : ℕ) : (orchidCodes n).card^38≤2^418*(n+3)^76*(2^(n+12))^15 := by
  simp only [orchidCodes,card_product,card_range]
  have lift : 2*((n+3)*(n*(orchidSamples n).card))≤2*((n+3)*((n+3)*(orchidSamples n).card)) :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega)))
  apply (Nat.pow_le_pow_left lift 38).trans
  rw [mul_pow,mul_pow,mul_pow]
  calc
    _ ≤ 2^38*((n+3)^38*((n+3)^38*((13*60)^38*(2^(n+12))^15))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (orchid_sample_count n)))
    _ = (2*(13*60))^38*(n+3)^76*(2^(n+12))^15 := by
      generalize n+3=x;ring
    _ ≤ _ := by
      have e : (2*(13*60):ℕ)^38≤2^418 := by decide
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ e)

#print axioms orchid_growth
#print axioms orchid_power

end FiveSeedForest
