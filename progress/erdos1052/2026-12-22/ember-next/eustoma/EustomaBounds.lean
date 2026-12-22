import EustomaIsolate

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem eust_roots (H : EustData e d f x j h u t (2*k) q)
    (sq : q=2^u+T^2) (high : u<k) : 2^k≤2*T ∧ T<2^k := by
  refine ⟨?_,eust_below H sq⟩
  have lo := H.bot
  have val : 2^k=2^(k-1)*2 := by rw [←pow_succ,Nat.sub_add_cancel (by omega)]
  rw [sq,mul_comm 2 k,pow_mul,val] at lo
  have lim : 2^u≤2^(k-1) := Nat.pow_le_pow_right (by decide) (by omega)
  rw [val]
  by_contra! no
  have cmp : T+1≤2^(k-1) := by omega
  nlinarith only [lo,lim,Nat.mul_le_mul_left (2^(k-1)) cmp,Nat.mul_le_mul_left T cmp,Nat.zero_le T]

theorem eust_error (H : EustData e d f x j h u t m q) :
    q*(2^j-d)+2^u<(2^(h-2+u))^2 := by
  have hit := Nat.mul_lt_mul_of_lt_of_lt H.top H.high.cap
  rw [←pow_add] at hit
  have le := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) H.term
  rw [←pow_mul,mul_comm _ 2]
  apply lt_of_lt_of_le _ (Nat.pow_le_pow_right (by decide) H.deep)
  rw [pow_add _ _ 2]
  norm_num
  omega

theorem eust_balance (H : EustData e d f x j h u t (2*k) q)
    (sq : q=2^u+T^2) (high : u<k) :
    (2^j-d)^2+(q*(2^j-d)+2^u) =
      (2^(h-2+u))^2*((2^(k+1-u)*T)^2+(2^(k+1-u))^2*2^u) := by
  have sc := H.scale
  have hh := H.high.high
  have prod : 2^j=(2^(h-2+u))^2*(2^(k+1-u))^2 := by
    rw [←pow_mul,←pow_mul,←pow_add]
    congr 1
    omega
  have first := H.high.first
  rw [←H.hu] at first
  calc
    _ = d*q+q*(2^j-d) := by rw [←first];ring
    _ = q*2^j := by rw [mul_comm d,←mul_add,Nat.add_sub_of_le H.high.below.le]
    _ = _ := by rw [sq,prod];ring

#print axioms eust_roots
#print axioms eust_error
#print axioms eust_balance

end FiveSeedForest
