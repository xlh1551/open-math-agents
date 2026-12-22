import GladiolusBound

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem haw_middle (band : LantanaBand d j x D (m-2) q)
    (up : q<2^m) (dn : 2^m<4*q) (pos : 0 < b) (flip : b%2≠m%2)
    (lo : 3*2^b+4≤4*q) (hi : 8*q≤9*2^b) : False := by
  have low : b≤m := by
    by_contra! no
    have lt := Nat.pow_le_pow_right (by decide : 0<2) (show m+1≤b by omega)
    rw [pow_succ] at lt
    omega
  have high : m≤b+2 := by
    by_contra! no
    have lt := Nat.pow_le_pow_right (by decide : 0<2) (show b+3≤m by omega)
    rw [pow_add] at lt
    omega
  have eq : 2^b=2^(m-2)*2 := by rw [←pow_succ,show m-2+1=b by omega]
  rw [eq] at lo hi
  exact lantana_middle band (by omega) (by omega)

theorem haw_square (big : 256≤X) (lo : 61*X≤64*T) (hi : 64*T≤67*X) :
    3*X^2+4≤4*T^2 ∧ 128*T^2≤141*X^2 := by
  have L := Nat.pow_le_pow_left lo 2
  have U := Nat.pow_le_pow_left hi 2
  have V := Nat.pow_le_pow_left big 2
  rw [mul_pow,mul_pow] at L U
  constructor <;> omega

#print axioms haw_middle
#print axioms haw_square

end FiveSeedForest
