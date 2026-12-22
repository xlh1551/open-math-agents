import HawthornLower

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem haw_split (big : 8≤a) (base : 8≤k) (dense : a+5≤2*k)
    (right : 32*R≤33*2^a) (bound : k+1+min k (t+1)+min (k+1+min k (t+1)) (2*t+1)<m)
    (dn : 2^m<4*q) (up : q<723*R^2) (sq : q=1+2*T^2)
    (near : T≤2^t+R) (div : 2^k≤R) : t+6≤a := by
  have cmp := Nat.pow_le_pow_left right 2
  rw [mul_pow,mul_pow,←pow_mul (2:ℕ),mul_comm a 2] at cmp
  have far : t<k := by
    by_contra! le
    have lim := Nat.pow_le_pow_right (by decide : 0<2) (show 2*a+13≤m by omega)
    rw [pow_add] at lim
    omega
  have half := Nat.pow_le_pow_right (by decide : 0<2) (show t+1≤k by omega)
  rw [pow_succ] at half
  have close := Nat.pow_le_pow_left (by omega : 2*T≤3*R) 2
  rw [mul_pow,mul_pow] at close
  have ge := Nat.pow_le_pow_right (by decide : 0<2) big
  have small := Nat.pow_le_pow_left ge 2
  rw [←pow_mul (2:ℕ) a,mul_comm a 2] at small
  have lt : m<2*a+5 := by
    by_contra! no
    have lim := Nat.pow_le_pow_right (by decide : 0<2) no
    rw [pow_add] at lim
    omega
  omega

#print axioms haw_split

end FiveSeedForest
