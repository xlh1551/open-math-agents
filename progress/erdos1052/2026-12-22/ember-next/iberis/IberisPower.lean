import IberisCount

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem ib_power (high : 2≤N) (limit : B^6≤N) :
    (ibSet N B).card^6≤2^27*(Nat.log 2 N)^9*N^5 := by
  let t := Nat.log 2 N
  let M := Nat.sqrt (2*N*t)
  have tp : 1≤t := Nat.le_log_of_pow_le (by decide) high
  have mp : 1≤M := ib_sqrt (by
    have := Nat.mul_le_mul (by omega : 1≤2*N) tp
    exact this)
  have mm : M^2≤2*N*t := by rw [sq];exact Nat.sqrt_le _
  have ub : B≤B^2*t*M := by
    have h : B≤B^2 := by nlinarith
    exact h.trans ((Nat.le_mul_of_pos_right _ tp).trans (Nat.le_mul_of_pos_right _ mp))
  have step : (ibSet N B).card≤16*B^2*t*M := by
    have cnt : (ibSet N B).card≤4*B+8*B^2*t*M := ib_count N B
    nlinarith only [cnt,ub,Nat.zero_le B]
  apply (Nat.pow_le_pow_left step 6).trans
  calc
    (16*B^2*t*M)^6 = 2^24*t^6*((B^6)^2*(M^2)^3) := by ring
    _ ≤ 2^24*t^6*(N^2*(2*N*t)^3) := Nat.mul_le_mul_left _
      (Nat.mul_le_mul (Nat.pow_le_pow_left limit 2) (Nat.pow_le_pow_left mm 3))
    _ = 2^27*(Nat.log 2 N)^9*N^5 := by unfold t;ring

#print axioms ib_power

end FiveSeedForest
