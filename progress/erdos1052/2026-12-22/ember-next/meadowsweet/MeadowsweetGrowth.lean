import MeadowsweetHeight

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem meadow_growth (big : 64≤y) : (256*y)^4≤2^y := by
  induction y, big using Nat.le_induction with
  | base => decide +kernel
  | succ y low ih =>
    have lift := Nat.pow_le_pow_left (by omega : 8*(256*(y+1))≤9*(256*y)) 4
    rw [mul_pow,mul_pow 9] at lift
    have up := Nat.mul_le_mul_left (9^4) ih
    rw [pow_succ 2 y]
    omega

theorem meadow_cap (c : MeadowCenter y A q) (cap : e≤4*A+4*y) : e<256*y*4^y := by
  have top := c.top
  have c1 := Nat.mul_le_mul_left (16*primorial y) c.below
  have c2 := Nat.mul_le_mul_left y (primorial_le_four_pow y)
  have c3 := Nat.mul_le_mul_left y (show 1≤4^y by exact Nat.one_le_pow _ _ (by decide))
  have pos := c.large
  nlinarith

theorem meadow_bits (c : MeadowCenter y A q) (cap : e≤4*A+4*y) :
    4*Nat.log 2 e<9*y := by
  by_cases zero : e=0
  · have := c.large
    rw [zero,Nat.log_zero_right]
    omega
  have eq : 4^y=(2:ℕ)^(2*y) := by rw [pow_mul];rfl
  have top : e^4<2^(9*y) := by
    calc
      e^4 < (256*y*4^y)^4 := Nat.pow_lt_pow_left (meadow_cap c cap) (by decide)
      _ = (256*y)^4*(4^y)^4 := by rw [mul_pow]
      _ ≤ 2^y*(4^y)^4 := Nat.mul_le_mul_right _ (meadow_growth c.large)
      _ = 2^(9*y) := by rw [eq,←pow_mul,←pow_add,show y+2*y*4=9*y by omega]
  have low := Nat.pow_le_pow_left (Nat.pow_log_le_self 2 zero) 4
  rw [←pow_mul] at low
  have := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp (low.trans_lt top)
  omega

#print axioms meadow_growth
#print axioms meadow_cap
#print axioms meadow_bits

end FiveSeedForest
