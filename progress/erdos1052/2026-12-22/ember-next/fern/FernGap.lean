import FernExclude

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem fern_round (k : ℕ) (res : d%8=1) (low : 2^k≤D) (sum : d+D=A)
    (dv : 8∣A) (short : 32*D<49*2^k) :
    4≤k ∧ 32*(D+1)≤49*2^k ∧ (32*D<34*2^k → 32*(D+1)≤34*2^k) := by
  by_cases size : k<5
  · interval_cases k <;> omega
  have : 32∣2^k := pow_dvd_pow 2 (by omega : 5≤k)
  omega

theorem fern_cap (prod : B*D^2+1=d*q) (sum : d+D=A)
    (bp : 0<B) (small : Q≤B) (dp : 0<d)
    (cap : 2048*B*(D+1)^2≤2401*Q*A) : 2048*q≤2401*Q := by
  apply Nat.le_of_mul_le_mul_left _ dp
  have le := Nat.mul_le_mul_right D small
  rw [←sum] at cap
  nlinarith only [prod,cap,bp,le,Nat.zero_le (B*D)]

theorem fern_contra (small : 2048*q≤2401*Q) (sq : Q^2=2*B) (no : 11*B<4*q^2) : False := by
  have le := Nat.pow_le_pow_left small 2
  rw [mul_pow,mul_pow,sq] at le
  omega

theorem fern_jump (prod : B*D^2+1=d*q) (sum : d+D=A)
    (le : 49*Q*A≤32*B*D^2) : 49*Q<32*q := by
  apply lt_of_mul_lt_mul_right _ (Nat.zero_le A)
  rw [←sum] at le ⊢
  nlinarith only [prod,le,Nat.zero_le (D*q)]

#print axioms fern_round
#print axioms fern_cap
#print axioms fern_contra
#print axioms fern_jump

end FiveSeedForest
